/- Installation orders: layers of one list, counted by hits on a fort band. -/
import Pmu.Lists
namespace Pmu
open Classical

/-- g 0 + … + g (m-1) -/
def su (m : Nat) (g : Nat → Nat) : Nat := sm m fun i => g (i-1)

theorem su_succ (m : Nat) (g : Nat → Nat) : su (m+1) g = su m g + g m := rfl
theorem su_congr {m : Nat} {f g : Nat → Nat} (h : ∀ i, i < m → f i = g i) : su m f = su m g :=
  sm_congr fun i _ _ => h _ (by omega)
theorem su_split (a b : Nat) (g : Nat → Nat) : su (a+b) g = su a g + su b fun i => g (a+i) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, su_succ, ih, su_succ, Nat.add_assoc]
theorem su_le (g : Nat → Nat) {a b : Nat} (h : a ≤ b) : su a g ≤ su b g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [su_split]; exact Nat.le_add_right _ _

/-- q full periods and a partial one -/
theorem su_period (A : Nat) (h : Nat → Nat) (q r : Nat) (hr : r ≤ A) :
    su (q*A+r) (fun i => h (i % A)) = q * su A h + su r h := by
  have one : ∀ r, r ≤ A → su r (fun i => h (i % A)) = su r h := fun r hr =>
    su_congr fun i hi => by rw [Nat.mod_eq_of_lt (by omega)]
  induction q with
  | zero => rw [Nat.zero_mul, Nat.zero_add, one r hr, Nat.zero_mul, Nat.zero_add]
  | succ q ih =>
    have e : (q+1)*A + r = A + (q*A + r) := by rw [Nat.succ_mul]; omega
    rw [e, su_split, one A (Nat.le_refl _)]
    have : (fun i => h ((A + i) % A)) = fun i => h (i % A) :=
      funext fun i => by rw [Nat.add_mod_left]
    rw [this, ih, Nat.succ_mul]; omega

theorem count_installed {n : Nat} (s : Nat → Site n) (m : Nat) (x : Site n) :
    installed s m x = su m fun i => on (s i = x) 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [su_succ, ← ih]
    unfold installed
    rw [List.range_succ, List.map_append, List.count_append]
    congr 1
    show List.count x [s m] = _
    by_cases h : s m = x
    · rw [on_pos h, h]; simp
    · rw [on_neg h]; exact List.count_eq_zero_of_not_mem (by simpa using fun e => h e.symm)

theorem mass_installed {n : Nat} (s : Nat → Site n) (m : Nat) (P : Nat → Nat → Prop) :
    mass n (ext (installed s m)) P =
      su m fun i => on (P ((s i).1.val+1) ((s i).2.val+1)) 1 := by
  induction m with
  | zero =>
    show _ = 0
    refine Eq.trans (tot_congr (g := fun _ _ => 0) fun i j a b c d => ?_) (tot_zero n)
    have : ext (installed s 0) i j = 0 := dif_pos ⟨⟨a, b⟩, c, d⟩
    rw [this]; by_cases h : P i j
    · rw [on_pos h]
    · rw [on_neg h]
  | succ m ih =>
    rw [su_succ, ← ih]
    have h1 := (s m).1.isLt
    have h2 := (s m).2.isLt
    have e : on (P ((s m).1.val+1) ((s m).2.val+1)) 1 =
        tot n fun i j => on (i = (s m).1.val+1) (on (j = (s m).2.val+1) (on (P i j) 1)) := by
      unfold tot
      have : ∀ i, (sm n fun j => on (i = (s m).1.val+1) (on (j = (s m).2.val+1) (on (P i j) 1)))
          = on (i = (s m).1.val+1) (on (P i ((s m).2.val+1)) 1) := fun i => by
        by_cases h : i = (s m).1.val+1
        · simp only [on_pos h]; exact sm_delta (by omega) (by omega) fun j => on (P i j) 1
        · simp only [on_neg h, sm_zero]
      simp only [this]
      exact (sm_delta (by omega) (by omega) fun i => on (P i ((s m).2.val+1)) 1).symm
    rw [e]; unfold mass; rw [← tot_add]
    refine tot_congr fun i j a b c d => ?_
    have x : ext (installed s (m+1)) i j = ext (installed s m) i j +
        on (i = (s m).1.val+1) (on (j = (s m).2.val+1) 1) := by
      have e1 : ∀ m, ext (installed s m) i j = installed s m (⟨i-1, by omega⟩, ⟨j-1, by omega⟩) :=
        fun m => dif_pos ⟨⟨a, b⟩, c, d⟩
      rw [e1, e1, count_installed, count_installed, su_succ]
      congr 1
      by_cases h : s m = (⟨i-1, by omega⟩, ⟨j-1, by omega⟩)
      · have g1 : (s m).1.val = i-1 := by rw [h]
        have g2 : (s m).2.val = j-1 := by rw [h]
        rw [on_pos h, on_pos (by omega), on_pos (by omega)]
      · rw [on_neg h]
        by_cases g : i = (s m).1.val+1
        · rw [on_pos g, on_neg]
          intro g'
          exact h (Prod.ext (Fin.ext (by show _ = i-1; omega)) (Fin.ext (by show _ = j-1; omega)))
        · rw [on_neg g]
    rw [x]
    by_cases h : P i j
    · simp only [on_pos h]
    · simp only [on_neg h]
      by_cases g : i = (s m).1.val+1
      · rw [on_pos g]; by_cases g' : j = (s m).2.val+1
        · rw [on_pos g']
        · rw [on_neg g']
      · rw [on_neg g]

theorem total_installed {n : Nat} (s : Nat → Site n) (m : Nat) : total (installed s m) = m := by
  have h := mass_installed s m fun _ _ => True
  have e : ∀ v, on True v = v := fun v => on_pos trivial v
  unfold mass at h
  simp only [e] at h
  rw [total_eq, h]
  unfold su; rw [sm_const, Nat.mul_one]

/-- the i-th site of a list, as a 0-based site -/
def siteAt (n : Nat) (hn : 0 < n) (l : List (Nat × Nat)) (i : Nat) : Site n :=
  (⟨((l.getD i (9,0)).1/8 - 1) % n, Nat.mod_lt _ hn⟩, ⟨((l.getD i (9,0)).1%8 - 1) % n, Nat.mod_lt _ hn⟩)

theorem hits_su {n : Nat} (hn : 0 < n) (P : Nat → Nat → Prop) (l : List (Nat × Nat))
    (h : ∀ e ∈ l, 1 ≤ e.1/8 ∧ e.1/8 ≤ n ∧ 1 ≤ e.1%8 ∧ e.1%8 ≤ n) (m : Nat) (hm : m ≤ l.length) :
    hits P l m = su m fun i => on (P ((siteAt n hn l i).1.val+1) ((siteAt n hn l i).2.val+1)) 1 := by
  induction l generalizing m with
  | nil => have : m = 0 := by simpa using hm
           subst this; rfl
  | cons e l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      have b := h e List.mem_cons_self
      have g := ih (fun e he => h e (List.mem_cons_of_mem _ he)) m (by simpa using hm)
      show on (P (e.1/8) (e.1%8)) 1 + hits P l m = _
      rw [g, Nat.add_comm m 1, su_split]
      congr 1
      · show _ = 0 + on (P ((e.1/8-1)%n+1) ((e.1%8-1)%n+1)) 1
        have e1 : (e.1/8-1) % n = e.1/8-1 := Nat.mod_eq_of_lt (by omega)
        have e2 : (e.1%8-1) % n = e.1%8-1 := Nat.mod_eq_of_lt (by omega)
        rw [e1, e2,
          Nat.sub_add_cancel b.1, Nat.sub_add_cancel b.2.2.1, Nat.zero_add]
      · refine su_congr fun i _ => ?_
        have : siteAt n hn (e :: l) (1+i) = siteAt n hn l i := by
          rw [Nat.add_comm]; rfl
        rw [this]

/-- b copies of the first A sites of s, then b copies of the next T sites -/
def layered {n : Nat} (s : Nat → Site n) (A T b i : Nat) : Site n :=
  if i < b*A then s (i % A) else s (A + (i - b*A) % T)

theorem layered_first {n : Nat} (s : Nat → Site n) (A T b : Nat) (g : Site n → Nat)
    (u r : Nat) (hr : r ≤ A) (h : u*A+r ≤ b*A) :
    su (u*A+r) (fun i => g (layered s A T b i)) = u * su A (fun i => g (s i)) + su r fun i => g (s i) := by
  rw [← su_period A (fun i => g (s i)) u r hr]
  exact su_congr fun i hi => by unfold layered; rw [if_pos (by omega)]

theorem layered_second {n : Nat} (s : Nat → Site n) (A T b : Nat) (g : Site n → Nat)
    (u r : Nat) (hr : r ≤ T) :
    su (b*A+(u*T+r)) (fun i => g (layered s A T b i)) = b * su A (fun i => g (s i)) +
      (u * su T (fun i => g (s (A+i))) + su r fun i => g (s (A+i))) := by
  rw [su_split]
  have h := layered_first s A T b g b 0 (Nat.zero_le _) (Nat.le_refl _)
  rw [Nat.add_zero] at h
  rw [h, ← su_period T (fun i => g (s (A+i))) u r hr]
  congr 1
  refine su_congr fun i _ => ?_
  unfold layered
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- no site is used more than b times -/
theorem layered_cap {n : Nat} (s : Nat → Site n) (A T b : Nat)
    (h : ∀ x, installed s (A+T) x ≤ 1) (m : Nat) (hm : m ≤ b*(A+T)) (x : Site n) :
    installed (layered s A T b) m x ≤ b := by
  rw [count_installed]
  refine Nat.le_trans (su_le _ hm) ?_
  have e : b*(A+T) = b*A+(b*T+0) := by rw [Nat.mul_add]; rfl
  rw [e, layered_second s A T b (fun y => on (y = x) 1) b 0 (Nat.zero_le _)]
  have hx := h x
  rw [count_installed, su_split] at hx
  have := Nat.mul_le_mul_left b hx
  rw [Nat.mul_add] at this
  show _ + (_ + 0) ≤ b
  omega

/-- One list: a hits after the first A sites, D after all A+T, and x after A+r. -/
theorem layered_hits {n : Nat} (s : Nat → Site n) (A T b a D : Nat) (g : Site n → Nat)
    (hA : a ≤ su A fun i => g (s i)) (hT : D ≤ su (A+T) fun i => g (s i)) :
    (∀ u r x, r ≤ A → u*A+r ≤ b*A → x ≤ su r (fun i => g (s i)) →
      a*u + x ≤ su (u*A+r) fun i => g (layered s A T b i)) ∧
    (∀ u r x, u < b → r ≤ T → x ≤ su (A+r) (fun i => g (s i)) →
      a*(b-u-1) + D*u + x ≤ su (b*A+(u*T+r)) fun i => g (layered s A T b i)) := by
  constructor
  · intro u r x hr h hx
    rw [layered_first s A T b g u r hr h]
    have := Nat.mul_le_mul_left u hA
    rw [Nat.mul_comm a u]; omega
  · intro u r x hu hr hx
    rw [layered_second s A T b g u r hr]
    rw [su_split] at hT hx
    obtain ⟨c, rfl⟩ : ∃ c, b = c + u + 1 := ⟨b-u-1, by omega⟩
    have e : c + u + 1 - u - 1 = c := by omega
    rw [e, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm a c, Nat.mul_comm D u]
    have h1 := Nat.mul_le_mul_left c hA
    have h2 := Nat.mul_le_mul_left u hT
    rw [Nat.mul_add] at h2
    omega

end Pmu
