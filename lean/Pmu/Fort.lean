/- Forts, their closed neighbourhoods ("bands"), and the obstruction criterion.
Internally rows and columns run over 1..n, so that 0 and n+1 are a virtual empty border. -/
import Pmu.Model
import Pmu.Sums
namespace Pmu
open Classical

/-- A nonempty set of sites such that no site outside has exactly one neighbour inside. -/
structure Fort (n : Nat) (F : Nat → Nat → Prop) : Prop where
  inside : ∀ {i j}, F i j → 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n
  some : ∃ i j, F i j
  up : ∀ {i j}, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ¬F i j → F (i-1) j →
    F (i+1) j ∨ F i (j-1) ∨ F i (j+1)
  down : ∀ {i j}, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ¬F i j → F (i+1) j →
    F (i-1) j ∨ F i (j-1) ∨ F i (j+1)
  left : ∀ {i j}, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ¬F i j → F i (j-1) →
    F i (j+1) ∨ F (i-1) j ∨ F (i+1) j
  right : ∀ {i j}, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ¬F i j → F i (j+1) →
    F i (j-1) ∨ F (i-1) j ∨ F (i+1) j

/-- The closed neighbourhood of F on the board. -/
def Band (n : Nat) (F : Nat → Nat → Prop) (i j : Nat) : Prop :=
  (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) ∧
    (F i j ∨ F (i-1) j ∨ F (i+1) j ∨ F i (j-1) ∨ F i (j+1))

/-- A load in coordinates 1..n, zero elsewhere. -/
def ext {n : Nat} (w : Load n) (i j : Nat) : Nat :=
  if h : (1 ≤ i ∧ i ≤ n) ∧ 1 ≤ j ∧ j ≤ n then w (⟨i-1, by omega⟩, ⟨j-1, by omega⟩) else 0

/-- Back to 0-based sites. -/
def load (n : Nat) (w : Nat → Nat → Nat) : Load n := fun x => w (x.1.val+1) (x.2.val+1)

theorem ext_load {n : Nat} (w : Nat → Nat → Nat) {i j : Nat} (a : 1 ≤ i) (b : i ≤ n)
    (c : 1 ≤ j) (d : j ≤ n) : ext (load n w) i j = w i j := by
  unfold ext load
  rw [dif_pos ⟨⟨a, b⟩, c, d⟩]
  show w (i-1+1) (j-1+1) = _
  rw [Nat.sub_add_cancel a, Nat.sub_add_cancel c]

theorem ext_site {n : Nat} (w : Load n) (x : Site n) : ext w (x.1.val+1) (x.2.val+1) = w x := by
  unfold ext
  rw [dif_pos ⟨⟨by omega, x.1.isLt⟩, by omega, x.2.isLt⟩]
  rfl

theorem sum_append' (l m : List Nat) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

theorem sum_fin (n : Nat) (g : Nat → Nat) :
    ((List.finRange n).map fun i => g (i.val+1)).sum = sm n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, sum_append', List.map_map]
    show ((List.finRange n).map fun i => g (i.val+1)).sum + _ = _
    rw [ih]; simp [sm]

theorem total_eq {n : Nat} (w : Load n) : total w = tot n (ext w) := by
  unfold total tot
  rw [← sum_fin]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [← sum_fin]
  congr 1
  exact List.map_congr_left fun j _ => (ext_site w (i, j)).symm

theorem total_load (n : Nat) (w : Nat → Nat → Nat) : total (load n w) = tot n w := by
  rw [total_eq]; exact tot_congr fun i j a b c d => ext_load w a b c d

/-- Sensors that miss the band of a fort never observe a site of the fort. -/
theorem fort_dark {n : Nat} {F : Nat → Nat → Prop} (hF : Fort n F) {S : Site n → Prop}
    (hS : ∀ x, S x → ¬Band n F (x.1.val+1) (x.2.val+1)) {x : Site n} (h : Observed S x) :
    ¬F (x.1.val+1) (x.2.val+1) := by
  induction h with
  | own h => 
    rename_i x
    exact fun f => hS _ h ⟨⟨by omega, x.1.isLt, by omega, x.2.isLt⟩, Or.inl f⟩
  | next h a =>
    rename_i x y
    intro f
    refine hS _ h ⟨⟨by omega, x.1.isLt, by omega, x.2.isLt⟩, ?_⟩
    rcases a with ⟨e, a | a⟩ | ⟨e, a | a⟩
    · rw [← e, ← a] at f; exact Or.inr (Or.inr (Or.inr (Or.inr f)))
    · rw [← e] at f; rw [← a]; exact Or.inr (Or.inr (Or.inr (Or.inl f)))
    · rw [← e, ← a] at f; exact Or.inr (Or.inr (Or.inl f))
    · rw [← e] at f; rw [← a]; exact Or.inr (Or.inl f)
  | force _ a _ ihx ihz =>
    rename_i x y _ _
    intro f
    have key : ∀ i j, F i j → (i ≠ y.1.val+1 ∨ j ≠ y.2.val+1) →
        ((x.1.val+1 = i ∧ (x.2.val+1+1 = j ∨ j + 1 = x.2.val+1)) ∨
         (x.2.val+1 = j ∧ (x.1.val+1+1 = i ∨ i + 1 = x.1.val+1))) → False := by
      intro i j g ne ad
      have b := hF.inside g
      refine ihz (⟨i-1, by omega⟩, ⟨j-1, by omega⟩) ?_ ?_ ?_
      · rcases ad with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨Fin.ext (by show x.1.val = i-1; omega), by
            show x.2.val + 1 = j - 1 ∨ j - 1 + 1 = x.2.val; omega⟩
        · exact Or.inr ⟨Fin.ext (by show x.2.val = j-1; omega), by
            show x.1.val + 1 = i - 1 ∨ i - 1 + 1 = x.1.val; omega⟩
      · intro e; subst e
        have : i - 1 + 1 = i := by omega
        have : j - 1 + 1 = j := by omega
        simp only at ne; omega
      · show F (i-1+1) (j-1+1)
        rw [Nat.sub_add_cancel b.1, Nat.sub_add_cancel b.2.2.1]; exact g
    have hx1 := x.1.isLt
    have hx2 := x.2.isLt
    rcases a with ⟨e, a | a⟩ | ⟨e, a | a⟩
    · have e' : y.1.val = x.1.val := by rw [e]
      rw [e', ← a] at f
      rcases hF.right (by omega) (by omega) (by omega) (by omega) ihx f with g | g | g <;>
        have b := hF.inside g <;> exact key _ _ g (by omega) (by omega)
    · have e' : y.1.val = x.1.val := by rw [e]
      have f2 : F (x.1.val+1) (x.2.val+1-1) := by
        rw [e', a] at f; exact f
      rcases hF.left (by omega) (by omega) (by omega) (by omega) ihx f2 with g | g | g <;>
        have b := hF.inside g <;> exact key _ _ g (by omega) (by omega)
    · have e' : y.2.val = x.2.val := by rw [e]
      rw [e', ← a] at f
      rcases hF.down (by omega) (by omega) (by omega) (by omega) ihx f with g | g | g <;>
        have b := hF.inside g <;> exact key _ _ g (by omega) (by omega)
    · have e' : y.2.val = x.2.val := by rw [e]
      have f2 : F (x.1.val+1-1) (x.2.val+1) := by
        rw [e', a] at f; exact f
      rcases hF.up (by omega) (by omega) (by omega) (by omega) ihx f2 with g | g | g <;>
        have b := hF.inside g <;> exact key _ _ g (by omega) (by omega)

/-- The unobserved sites. -/
def Dark {n : Nat} (S : Site n → Prop) (i j : Nat) : Prop :=
  ∃ x : Site n, x.1.val + 1 = i ∧ x.2.val + 1 = j ∧ ¬Observed S x

theorem dark_fort {n : Nat} {S : Site n → Prop} {x₀ : Site n} (h : ¬Observed S x₀) :
    Fort n (Dark S) := by
  -- a site outside the dark set is observed, so it cannot have exactly one dark neighbour
  have key : ∀ (x y : Site n), ¬Dark S (x.1.val+1) (x.2.val+1) → Adj x y → ¬Observed S y →
      ∃ z, Adj x z ∧ z ≠ y ∧ ¬Observed S z := by
    intro x y hx a hy
    have ox : Observed S x := Classical.byContradiction fun c => hx ⟨x, rfl, rfl, c⟩
    refine Classical.byContradiction fun c => hy (Observed.force ox a fun z az ne => ?_)
    exact Classical.byContradiction fun d => c ⟨z, az, ne, d⟩
  have main : ∀ {i j i' j' : Nat}, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ¬Dark S i j → Dark S i' j' →
      ((i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i))) →
      ∃ a b, Dark S a b ∧ (a ≠ i' ∨ b ≠ j') ∧
        ((i = a ∧ (j + 1 = b ∨ b + 1 = j)) ∨ (j = b ∧ (i + 1 = a ∨ a + 1 = i))) := by
    intro i j i' j' a b c d hx hy ad
    obtain ⟨y, y1, y2, oy⟩ := hy
    let x : Site n := (⟨i-1, by omega⟩, ⟨j-1, by omega⟩)
    have x1 : x.1.val = i - 1 := rfl
    have x2 : x.2.val = j - 1 := rfl
    obtain ⟨z, az, ne, oz⟩ := key x y (by
      rw [x1, x2, Nat.sub_add_cancel a, Nat.sub_add_cancel c]; exact hx) (by
      rcases ad with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨Fin.ext (by omega), by omega⟩
      · exact Or.inr ⟨Fin.ext (by omega), by omega⟩) oy
    refine ⟨z.1.val+1, z.2.val+1, ⟨z, rfl, rfl, oz⟩, ?_, ?_⟩
    · refine Classical.byContradiction fun g => ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · rcases az with ⟨p, q⟩ | ⟨p, q⟩
      · have := congrArg Fin.val p; omega
      · have := congrArg Fin.val p; omega
  have ins : ∀ {i j}, Dark S i j → 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n := by
    rintro i j ⟨x, a, b, _⟩
    have := x.1.isLt; have := x.2.isLt; omega
  refine ⟨ins, ⟨_, _, x₀, rfl, rfl, h⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i j a b c d hx hy
    have iy := ins hy
    obtain ⟨p, q, hz, ne, ad⟩ := main a b c d hx hy (by omega)
    have tr : ∀ u v, p = u → q = v → Dark S u v := fun u v e f => e ▸ f ▸ hz
    rcases ad with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
    all_goals first
      | (exfalso; omega)
      | exact Or.inl (tr _ _ (by omega) (by omega))
      | exact Or.inr (Or.inl (tr _ _ (by omega) (by omega)))
      | exact Or.inr (Or.inr (tr _ _ (by omega) (by omega)))

/-- **Obstruction criterion.** A placement tolerates k failures iff every fort band carries
more than k devices. -/
theorem tolerates_iff {n k : Nat} (w : Load n) :
    Tolerates k w ↔ ∀ F, Fort n F → k + 1 ≤ mass n (ext w) (Band n F) := by
  constructor
  · intro h F hF
    refine Classical.byContradiction fun lt => ?_
    let f : Load n := load n fun i j => on (Band n F i j) (ext w i j)
    have hf : ∀ x, f x ≤ w x := fun x => by
      have := on_le (Band n F (x.1.val+1) (x.2.val+1)) (ext w (x.1.val+1) (x.2.val+1))
      rw [ext_site] at this
      show on _ (ext w _ _) ≤ _
      rw [ext_site]; exact this
    have ht : total f ≤ k := by
      have e : total f = mass n (ext w) (Band n F) := total_load n _
      omega
    obtain ⟨i, j, hij⟩ := hF.some
    have b := hF.inside hij
    refine fort_dark hF (S := fun y => 0 < w y - f y) ?_
      (h f hf ht (⟨i-1, by omega⟩, ⟨j-1, by omega⟩)) ?_
    · intro x hx hb
      have : f x = w x := by
        show on _ (ext w _ _) = _
        rw [on_pos hb, ext_site]
      omega
    · show F (i-1+1) (j-1+1)
      rw [Nat.sub_add_cancel b.1, Nat.sub_add_cancel b.2.2.1]; exact hij
  · intro h f hf ht x
    refine Classical.byContradiction fun hx => ?_
    have hF := dark_fort hx
    have h1 := h _ hF
    have h2 : mass n (ext w) (Band n (Dark fun y => 0 < w y - f y)) ≤ tot n (ext f) := by
      refine tot_le fun i j a b c d => ?_
      by_cases hb : Band n (Dark fun y => 0 < w y - f y) i j
      · rw [on_pos hb]
        let y : Site n := (⟨i-1, by omega⟩, ⟨j-1, by omega⟩)
        have e1 : ext w i j = w y := dif_pos ⟨⟨a, b⟩, c, d⟩
        have e2 : ext f i j = f y := dif_pos ⟨⟨a, b⟩, c, d⟩
        rw [e1, e2]
        refine Classical.byContradiction fun lt => ?_
        have hy : 0 < w y - f y := by omega
        rcases hb.2 with g | g | g | g | g <;> obtain ⟨z, z1, z2, oz⟩ := g
        · refine oz (Observed.own ?_)
          have : z = y := Prod.ext (Fin.ext (by show _ = i-1; omega)) (Fin.ext (by show _ = j-1; omega))
          rw [this]; exact hy
        all_goals refine oz (Observed.next (x := y) hy ?_)
        · exact Or.inr ⟨Fin.ext (by show j-1 = _; omega), by show i-1+1 = _ ∨ _ = i-1; omega⟩
        · exact Or.inr ⟨Fin.ext (by show j-1 = _; omega), by show i-1+1 = _ ∨ _ = i-1; omega⟩
        · exact Or.inl ⟨Fin.ext (by show i-1 = _; omega), by show j-1+1 = _ ∨ _ = j-1; omega⟩
        · exact Or.inl ⟨Fin.ext (by show i-1 = _; omega), by show j-1+1 = _ ∨ _ = j-1; omega⟩
      · rw [on_neg hb]; exact Nat.zero_le _
    rw [← total_eq] at h2
    omega

theorem tolerates_load {n k : Nat} (w : Nat → Nat → Nat) :
    Tolerates k (load n w) ↔ ∀ F, Fort n F → k + 1 ≤ mass n w (Band n F) := by
  rw [tolerates_iff]
  have e : ∀ P, mass n (ext (load n w)) P = mass n w P := fun P =>
    tot_congr fun i j a b c d => by rw [ext_load w a b c d]
  simp only [e]

end Pmu
