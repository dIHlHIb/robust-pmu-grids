/- The definitions of `Model.lean` agree with the wording of the literature:
* observation as a process in rounds, with the rule "an observed site with exactly one
  unobserved neighbour observes it";
* "exactly k devices fail" instead of "at most k". -/
import Pmu.Fort
namespace Pmu

/-- Round 0: the sites with a device and their neighbours. In each later round every observed
site with exactly one unobserved neighbour observes that neighbour. -/
def Round {n : Nat} (S : Site n → Prop) : Nat → Site n → Prop
  | 0, y => S y ∨ ∃ x, S x ∧ Adj x y
  | r+1, y => Round S r y ∨
      ∃ x, Round S r x ∧ Adj x y ∧ ¬Round S r y ∧ ∀ z, Adj x z → ¬Round S r z → z = y

theorem Round.mono {n : Nat} {S : Site n → Prop} {r s : Nat} (h : r ≤ s) {y : Site n}
    (a : Round S r y) : Round S s y := by
  induction h with
  | refl => exact a
  | step _ ih => exact Or.inl ih

/-- finitely many sites are all observed at one common round -/
theorem common {n : Nat} {S : Site n → Prop} {P : Site n → Prop}
    (h : ∀ z, P z → ∃ r, Round S r z) : ∃ r, ∀ z, P z → Round S r z := by
  have line : ∀ (m : Nat) (Q : Nat → Nat → Prop), (∀ i, i < m → ∃ r, ∀ s, r ≤ s → Q i s) →
      ∃ r, ∀ i, i < m → ∀ s, r ≤ s → Q i s := by
    intro m Q
    induction m with
    | zero => intro _; exact ⟨0, fun i a => by omega⟩
    | succ m ih =>
      intro g
      obtain ⟨r, hr⟩ := ih fun i a => g i (by omega)
      obtain ⟨q, hq⟩ := g m (by omega)
      refine ⟨max r q, fun i a s l => ?_⟩
      by_cases e : i = m
      · subst e; exact hq s (by omega)
      · exact hr i (by omega) s (by omega)
  have one : ∀ i j, ∃ r, ∀ s, r ≤ s → ∀ (a : i < n) (b : j < n), P (⟨i, a⟩, ⟨j, b⟩) →
      Round S s (⟨i, a⟩, ⟨j, b⟩) := by
    intro i j
    by_cases c : ∃ (a : i < n) (b : j < n), P (⟨i, a⟩, ⟨j, b⟩)
    · obtain ⟨a, b, p⟩ := c
      obtain ⟨r, hr⟩ := h _ p
      exact ⟨r, fun s l _ _ _ => hr.mono l⟩
    · exact ⟨0, fun s _ a b p => (c ⟨a, b, p⟩).elim⟩
  obtain ⟨r, hr⟩ := line n (fun i s => ∀ j, j < n → ∀ (a : i < n) (b : j < n),
      P (⟨i, a⟩, ⟨j, b⟩) → Round S s (⟨i, a⟩, ⟨j, b⟩)) fun i _ => by
    obtain ⟨r, hr⟩ := line n (fun j s => ∀ (a : i < n) (b : j < n),
      P (⟨i, a⟩, ⟨j, b⟩) → Round S s (⟨i, a⟩, ⟨j, b⟩)) fun j _ => one i j
    exact ⟨r, fun s l j hj => hr j hj s l⟩
  exact ⟨r, fun z p => hr z.1.val z.1.isLt r (Nat.le_refl _) z.2.val z.2.isLt z.1.isLt z.2.isLt p⟩

/-- **`Observed` is the result of the usual process.** -/
theorem observed_iff_rounds {n : Nat} (S : Site n → Prop) (y : Site n) :
    Observed S y ↔ ∃ r, Round S r y := by
  constructor
  · intro h
    induction h with
    | own h => exact ⟨0, Or.inl h⟩
    | next h a => exact ⟨0, Or.inr ⟨_, h, a⟩⟩
    | force _ a _ ihx ihz =>
      rename_i x y _ _
      obtain ⟨r, hr⟩ := ihx
      obtain ⟨q, hq⟩ := common (P := fun z => Adj x z ∧ z ≠ y) fun z p => ihz z p.1 p.2
      refine ⟨max r q + 1, ?_⟩
      by_cases c : Round S (max r q) y
      · exact Or.inl c
      · refine Or.inr ⟨x, hr.mono (by omega), a, c, fun z az nz => ?_⟩
        exact Classical.byContradiction fun ne => nz ((hq z ⟨az, ne⟩).mono (by omega))
  · rintro ⟨r, h⟩
    induction r generalizing y with
    | zero =>
      rcases h with h | ⟨x, h, a⟩
      · exact Observed.own h
      · exact Observed.next h a
    | succ r ih =>
      rcases h with h | ⟨x, h, a, _, u⟩
      · exact ih y h
      · refine Observed.force (ih x h) a fun z az ne => ih z ?_
        exact Classical.byContradiction fun c => ne (u z az c)

theorem Observed.mono {n : Nat} {S T : Site n → Prop} (h : ∀ x, S x → T x) {y : Site n}
    (o : Observed S y) : Observed T y := by
  induction o with
  | own a => exact Observed.own (h _ a)
  | next a b => exact Observed.next (h _ a) b
  | force _ a _ ihx ihz => exact Observed.force ihx a ihz

/-- a smaller loss extends to a loss of exactly k devices, if there are that many -/
theorem extend_loss {n : Nat} {w : Load n} (d : Nat) : ∀ f : Load n, (∀ x, f x ≤ w x) →
    total f + d ≤ total w → ∃ g : Load n, (∀ x, f x ≤ g x) ∧ (∀ x, g x ≤ w x) ∧
      total g = total f + d := by
  induction d with
  | zero => intro f hf _; exact ⟨f, fun _ => Nat.le_refl _, hf, rfl⟩
  | succ d ih =>
    intro f hf ht
    obtain ⟨g, g1, g2, g3⟩ := ih f hf (by omega)
    have ⟨x, hx⟩ : ∃ x, g x < w x := Classical.byContradiction fun no => by
      have : ∀ x, w x ≤ g x := fun x => Nat.le_of_not_lt fun l => no ⟨x, l⟩
      have : total w ≤ total g := by
        rw [total_eq, total_eq]
        refine tot_le fun i j a b c d => ?_
        have e : ∀ v : Load n, ext v i j = v (⟨i-1, by omega⟩, ⟨j-1, by omega⟩) :=
          fun v => dif_pos ⟨⟨a, b⟩, c, d⟩
        rw [e, e]; exact this _
      omega
    refine ⟨fun y => g y + if y = x then 1 else 0, fun y => ?_, fun y => ?_, ?_⟩
    · exact Nat.le_trans (g1 y) (Nat.le_add_right _ _)
    · show g y + (if y = x then 1 else 0) ≤ w y
      by_cases e : y = x
      · rw [if_pos e, e]; exact hx
      · rw [if_neg e]; exact g2 y
    · rw [← Nat.add_assoc, ← g3, total_eq, total_eq]
      have h1 := x.1.isLt
      have h2 := x.2.isLt
      have one : 1 = tot n fun i j => on (i = x.1.val+1) (on (j = x.2.val+1) 1) := by
        have : ∀ i, (sm n fun j => on (i = x.1.val+1) (on (j = x.2.val+1) 1)) =
            on (i = x.1.val+1) 1 := fun i => by
          by_cases c : i = x.1.val+1
          · simp only [on_pos c]; exact sm_delta (by omega) (by omega) fun _ => 1
          · simp only [on_neg c, sm_zero]
        unfold tot; simp only [this]
        exact (sm_delta (by omega) (by omega) fun _ => 1).symm
      rw [show tot n (ext g) + 1 = tot n (ext g) +
        tot n fun i j => on (i = x.1.val+1) (on (j = x.2.val+1) 1) by rw [← one], ← tot_add]
      refine tot_congr fun i j a b c d => ?_
      have e : ∀ v : Load n, ext v i j = v (⟨i-1, by omega⟩, ⟨j-1, by omega⟩) :=
        fun v => dif_pos ⟨⟨a, b⟩, c, d⟩
      rw [e, e]
      congr 1
      by_cases q : ((⟨i-1, by omega⟩, ⟨j-1, by omega⟩) : Site n) = x
      · have q1 : i - 1 = x.1.val := congrArg (fun y : Site n => y.1.val) q
        have q2 : j - 1 = x.2.val := congrArg (fun y : Site n => y.2.val) q
        rw [if_pos q, on_pos (by omega), on_pos (by omega)]
      · rw [if_neg q]
        by_cases r : i = x.1.val+1
        · rw [on_pos r, on_neg]
          intro r'
          exact q (Prod.ext (Fin.ext (by show i-1 = _; omega)) (Fin.ext (by show j-1 = _; omega)))
        · rw [on_neg r]

/-- **At most k failures and exactly k failures are the same** once k devices are installed.
(With fewer than k devices nothing can lose exactly k; such a placement tolerates nothing.) -/
theorem tolerates_iff_exact {n : Nat} (hn : 1 ≤ n) (k : Nat) (w : Load n) :
    Tolerates k w ↔ k ≤ total w ∧ ∀ f : Load n, (∀ x, f x ≤ w x) → total f = k →
      ∀ x, Observed (fun y => 0 < w y - f y) x := by
  constructor
  · intro h
    refine ⟨?_, fun f hf e => h f hf (Nat.le_of_eq e)⟩
    refine Nat.le_of_not_lt fun l => ?_
    have o := h w (fun _ => Nat.le_refl _) (by omega) (⟨0, hn⟩, ⟨0, hn⟩)
    have none : ∀ y, ¬Observed (fun y => 0 < w y - w y) y := fun y o => by
      induction o with
      | own a => omega
      | next a _ => omega
      | force _ _ _ ih _ => exact ih
    exact none _ o
  · rintro ⟨h1, h2⟩ f hf e x
    obtain ⟨g, g1, g2, g3⟩ := extend_loss (w := w) (k - total f) f hf (by omega)
    refine (h2 g g2 (by omega) x).mono fun y hy => ?_
    have := g1 y
    omega

end Pmu
