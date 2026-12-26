/- The unrestricted placement for large squares (Section 8) and the full board. -/
import Pmu.Flow
import Pmu.Diagonal
namespace Pmu

theorem sm_prefix {n L : Nat} (h : L ≤ n) (f : Nat → Nat) :
    sm n (fun i => on (i ≤ L) (f i)) = sm L f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sm_split, sm_congr (n := d) (g := fun _ => 0), sm_zero, Nat.add_zero]
  · exact sm_congr fun i _ b => on_pos b _
  · intro i a _; exact on_neg (by omega) _

/-- a row of the weighted board costs n+108, the first two and last two rows 9n more -/
theorem wt_row {n i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) : sm n (fun j => wt n i j) ≤
    n + 108 + (on (1 ≤ i ∧ i < 1 + 2) (9*n) + on (n - 1 ≤ i ∧ i < n - 1 + 2) (9*n)) := by
  by_cases a : i ≤ 2 ∨ n ≤ i + 1
  · have : sm n (fun j => wt n i j) ≤ n * 10 := by
      rw [← sm_const]
      exact sm_le fun j _ _ => by unfold wt; have := on_le (Marked n i j) 9; omega
    by_cases b : 1 ≤ i ∧ i < 1 + 2
    · rw [on_pos b]; omega
    · rw [on_neg b, on_pos (by omega)]; omega
  · rw [on_neg (by omega), on_neg (by omega)]
    have : sm n (fun j => wt n i j) ≤ sm n (fun j => 1 + ((on (1 ≤ j ∧ j < 1 + 1) 9 +
        on (n ≤ j ∧ j < n + 1) 9) + (on (i - 2 ≤ j ∧ j < i - 2 + 5) 9 +
        on (n - 1 - i ≤ j ∧ j < n - 1 - i + 5) 9))) := by
      refine sm_le fun j j1 j2 => ?_
      unfold wt
      by_cases m : Marked n i j
      · rw [on_pos m]
        by_cases c1 : 1 ≤ j ∧ j < 1 + 1
        · rw [on_pos c1]; omega
        by_cases c2 : n ≤ j ∧ j < n + 1
        · rw [on_pos c2]; omega
        by_cases c3 : i - 2 ≤ j ∧ j < i - 2 + 5
        · rw [on_pos c3]; omega
        · rw [on_pos (P := n - 1 - i ≤ j ∧ j < n - 1 - i + 5) (by unfold Marked at m; omega)]; omega
      · rw [on_neg m]; omega
    rw [sm_add, sm_add, sm_add, sm_add, sm_const] at this
    have := sm_interval n 1 1 9
    have := sm_interval n n 1 9
    have := sm_interval n (i-2) 5 9
    have := sm_interval n (n-1-i) 5 9
    omega

theorem wt_cost {n L : Nat} (h : L ≤ n) :
    sm L (fun i => sm n fun j => wt n i j) ≤ L * (n + 108) + 36 * n := by
  refine Nat.le_trans (sm_le fun i a b => wt_row a (by omega)) ?_
  rw [sm_add L (fun _ => n + 108), sm_const, sm_add]
  have := sm_interval L 1 2 (9*n)
  have := sm_interval L (n-1) 2 (9*n)
  omega

/-- unrestricted placement: q weighted boards and L more weighted rows -/
theorem free_upper {n : Nat} (hn : 2 ≤ n) (t : Nat) : ∃ w : Nat → Nat → Nat,
    (∀ F, Fort n F → t ≤ mass n w (Band n F)) ∧
    6 * tot n w ≤ n*t + 144*t + 234*n + 1404 := by
  have ⟨q, r, e, hr⟩ : ∃ q r, t = 6*n*q + r ∧ r < 6*n :=
    ⟨t/(6*n), t%(6*n), (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
  have ⟨L, L1, L2, L3⟩ : ∃ L, L ≤ n ∧ 6*L ≤ r + 13 ∧ (L = n ∨ r + 8 ≤ 6*L) :=
    ⟨min n ((r+13)/6), by omega, by omega, by omega⟩
  refine ⟨fun i j => q * wt n i j + on (i ≤ L) (wt n i j), fun F hF => ?_, ?_⟩
  · rw [mass_add, mass_mul]
    have ⟨h1, h2⟩ := hF.weight
    have h3 : 6*n ≤ mass n (wt n) (Band n F) := h2
    have h4 : mass n (fun i j => on (i ≤ L) (wt n i j)) (Band n F) = sm L (W n F) := by
      rw [← sm_prefix L1]
      refine sm_congr fun i _ _ => ?_
      by_cases a : i ≤ L
      · simp only [on_pos a]; rfl
      · simp only [on_neg a]
        refine Eq.trans (sm_congr (g := fun _ => 0) fun j _ _ => ?_) (sm_zero n)
        by_cases b : Band n F i j
        · rw [on_pos b]
        · rw [on_neg b]
    have h5 : r ≤ sm L (W n F) := by
      rcases L3 with l | l
      · subst l; omega
      · have := h1 0 L (by omega)
        simp only [Nat.zero_add] at this
        have e : sm L (fun i => W n F i) = sm L (W n F) := rfl
        omega
    have h6 := Nat.mul_le_mul_left q h3
    rw [Nat.mul_comm q (6*n)] at h6
    rw [h4, e]; omega
  · rw [tot_add, tot_mul]
    have c1 : tot n (wt n) ≤ n * (n + 144) := by
      have := wt_cost (Nat.le_refl n)
      rw [Nat.mul_add] at this ⊢
      show sm n (fun i => sm n fun j => wt n i j) ≤ _
      omega
    have c2 : tot n (fun i j => on (i ≤ L) (wt n i j)) ≤ L * (n + 108) + 36 * n := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (wt_cost L1)
      rw [← sm_prefix L1]
      refine sm_congr fun i _ _ => ?_
      by_cases a : i ≤ L
      · simp only [on_pos a]
      · simp only [on_neg a]; exact sm_zero n
    have c3 : 6 * (q * tot n (wt n)) ≤ (6*n*q) * (n+144) := by
      have := Nat.mul_le_mul_left (6*q) c1
      have e1 : 6*q*(n*(n+144)) = (6*n*q) * (n+144) := by ac_rfl
      have e2 : 6*q*tot n (wt n) = 6*(q*tot n (wt n)) := Nat.mul_assoc _ _ _
      omega
    have c4 : 6 * (L*(n+108)) ≤ r*(n+144) + 13*(n+108) := by
      have a := Nat.mul_le_mul_right (n+108) L2
      rw [Nat.mul_assoc, Nat.add_mul] at a
      have b := Nat.mul_le_mul_left r (show n+108 ≤ n+144 by omega)
      omega
    have c5 : n*t + 144*t = (6*n*q)*(n+144) + r*(n+144) := by
      rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm]
      exact congrArg (· * (n+144)) e
    omega

/-- b devices on every site tolerate every loss below (3n-2)b -/
theorem full_board {n : Nat} (hn : 2 ≤ n) (b : Nat) {F : Nat → Nat → Prop} (hF : Fort n F) :
    (3*n-2)*b ≤ mass n (fun _ _ => b) (Band n F) := by
  have h := hF.raw hn 0 n (by omega)
  simp only [Nat.zero_add] at h
  have e : mass n (fun _ _ => b) (Band n F) = b * sm n (rc n F) := by
    rw [← sm_mul]
    refine sm_congr fun i _ _ => ?_
    unfold rc
    rw [← sm_mul]
    exact sm_congr fun j _ _ => by rw [← on_mul, Nat.mul_one]
  have e2 : sm n (fun i => rc n F i) = sm n (rc n F) := rfl
  rw [e, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

end Pmu
