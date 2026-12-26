/-
The final statements. All definitions used here are in `Model.lean`:
`IsMinimum n k cap m` says that m is the smallest number of devices (PMUs) on the n by n grid
such that, whichever at most k devices fail, the remaining ones observe the whole grid. With
`cap = none` any number of devices may share a site, with `cap = some b` at most b.
-/
import Pmu.Small
import Pmu.Large
import Pmu.Rounds
namespace Pmu

/-! ### The question of Bjorkman, Conrad and Flagg on the six by six grid -/

/-- The six by six grid needs exactly ⌈8(k+1)/5⌉ devices to tolerate k failures. -/
theorem six (k : Nat) : IsMinimum 6 k none ((8*(k+1) + 4)/5) := exact6 k none trivial

/-- With at most b devices per site the minimum is max(⌈8(k+1)/5⌉, 2(k+1)-4b) … -/
theorem six_capped (b k : Nat) (h : k + 1 ≤ 16*b) :
    IsMinimum 6 k (some b) (max ((8*(k+1) + 4)/5) (2*(k+1) - 4*b)) := exact6 k (some b) h

/-- … as long as k+1 ≤ 16b; beyond that no placement works. -/
theorem six_feasible (b k : Nat) :
    (∃ w : Load 6, Within (some b) w ∧ Tolerates k w) ↔ k + 1 ≤ 16*b := feasible6 k (some b)

/-! ### Sides five and four -/

theorem five (k : Nat) : IsMinimum 5 k none ((3*(k+1) + 1)/2) := exact5 k none trivial
theorem five_capped (b k : Nat) (h : k + 1 ≤ 13*b) :
    IsMinimum 5 k (some b) (max ((3*(k+1) + 1)/2) (2*(k+1) - 5*b)) := exact5 k (some b) h
theorem five_feasible (b k : Nat) :
    (∃ w : Load 5, Within (some b) w ∧ Tolerates k w) ↔ k + 1 ≤ 13*b := feasible5 k (some b)

theorem four (k : Nat) : IsMinimum 4 k none ((4*(k+1) + 2)/3) := exact4 k none trivial
theorem four_capped (b k : Nat) (h : k + 1 ≤ 10*b) :
    IsMinimum 4 k (some b) (max ((4*(k+1) + 2)/3) (2*(k+1) - 4*b)) := exact4 k (some b) h
theorem four_feasible (b k : Nat) :
    (∃ w : Load 4, Within (some b) w ∧ Tolerates k w) ↔ k + 1 ≤ 10*b := feasible4 k (some b)

/-! ### Optimal installation orders

For each capacity there is one sequence of sites such that, for every k, its beginning of
minimal length tolerates k failures. No device is ever moved. -/

/-- `s` is an installation order that is optimal for every feasible k at once. -/
def OptimalOrder (n : Nat) (cap : Option Nat) (s : Nat → Site n) : Prop :=
  ∀ k, (∃ w : Load n, Within cap w ∧ Tolerates k w) →
    ∃ m, IsMinimum n k cap m ∧ Within cap (installed s m) ∧ Tolerates k (installed s m) ∧
      total (installed s m) = m

theorem optimal_order_six (cap : Option Nat) : ∃ s, OptimalOrder 6 cap s := by
  obtain ⟨s, h⟩ := order6 cap
  exact ⟨s, fun k f => by
    have f := (feasible6 k cap).1 f
    exact ⟨_, exact6 k cap f, (h k f).1, (h k f).2, total_installed _ _⟩⟩
theorem optimal_order_five (cap : Option Nat) : ∃ s, OptimalOrder 5 cap s := by
  obtain ⟨s, h⟩ := order5 cap
  exact ⟨s, fun k f => by
    have f := (feasible5 k cap).1 f
    exact ⟨_, exact5 k cap f, (h k f).1, (h k f).2, total_installed _ _⟩⟩
theorem optimal_order_four (cap : Option Nat) : ∃ s, OptimalOrder 4 cap s := by
  obtain ⟨s, h⟩ := order4 cap
  exact ⟨s, fun k f => by
    have f := (feasible4 k cap).1 f
    exact ⟨_, exact4 k cap f, (h k f).1, (h k f).2, total_installed _ _⟩⟩

/-! ### All squares -/

/-- Every placement that tolerates k failures has at least (k+1)⌈(n+2)/3⌉/2 devices. -/
theorem general_lower (n k : Nat) (hn : 2 ≤ n) (w : Load n) (h : Tolerates k w) :
    (k+1) * ((n+2 + 2)/3) ≤ 2 * total w := by
  have := lower_general hn h
  rwa [show (n+2+2)/3 = (n+1)/3+1 by omega]

/-- Without a capacity, n(k+1)/6 + 24(k+1) + 39n + 234 devices suffice (times six). -/
theorem general_upper (n k : Nat) (hn : 2 ≤ n) : ∃ w : Load n, Tolerates k w ∧
    6 * total w ≤ n*(k+1) + 144*(k+1) + 234*n + 1404 := by
  obtain ⟨w, h1, h2⟩ := free_upper hn (k+1)
  exact ⟨load n w, (tolerates_load w).2 h1, by rw [total_load]; exact h2⟩

/-- With at most b devices per site, k failures can be tolerated iff k+1 ≤ (3n-2)b. -/
theorem general_feasible (n k b : Nat) (hn : 2 ≤ n) :
    (∃ w : Load n, Within (some b) w ∧ Tolerates k w) ↔ k + 1 ≤ (3*n-2)*b := by
  constructor
  · rintro ⟨w, h1, h2⟩; exact cap_general hn h2 h1
  · intro h
    exact ⟨load n fun _ _ => b, fun _ => Nat.le_refl _,
      (tolerates_load _).2 fun F hF => Nat.le_trans h (full_board hn b hF)⟩

/-- In all these cases n(k+1)/6 + 40n + 80(k+1)√n devices suffice (times six; s ≤ √n). -/
theorem general_upper_capped (n k b : Nat) (hn : 2 ≤ n) (h : k + 1 ≤ (3*n-2)*b) :
    ∃ s, s*s ≤ n ∧ ∃ w : Load n, Within (some b) w ∧ Tolerates k w ∧
      6 * total w ≤ n*(k+1) + 240*n + 480*((k+1)*s) := by
  obtain ⟨s, s1, s2⟩ := root n
  obtain ⟨w, h0, h1, h2⟩ := bounded_upper hn s1 s2 h
  exact ⟨s, s1, load n w, fun _ => h0 _ _, (tolerates_load w).2 h1, by rw [total_load]; exact h2⟩

/-- If some placement tolerates k failures then a minimum exists. -/
theorem minimum_exists (n k : Nat) (cap : Option Nat)
    (h : ∃ w : Load n, Within cap w ∧ Tolerates k w) : ∃ m, IsMinimum n k cap m := by
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨m, a, b⟩ := exists_min
    (P := fun m => ∃ w : Load n, Within cap w ∧ Tolerates k w ∧ total w = m) ⟨_, w, h1, h2, rfl⟩
  exact ⟨m, a, fun w h1 h2 => b _ ⟨w, h1, h2, rfl⟩⟩

/-- **The leading term is n(k+1)/6** when n and k both grow, uniformly over all capacities:
for every M there is a bound N such that for all n, k ≥ N and every capacity the minimum m
satisfies n(k+1) ≤ 6m ≤ (1 + 1/M) n(k+1). -/
theorem leading_term (M : Nat) : ∃ N, ∀ n k, N ≤ n → N ≤ k → ∀ cap m, IsMinimum n k cap m →
    n*(k+1) ≤ 6*m ∧ M*(6*m) ≤ (M+1)*(n*(k+1)) := by
  refine ⟨(1800*M+2)*(1800*M+2), fun n k hn hk cap m ⟨⟨w0, a1, a2, a3⟩, a4⟩ => ?_⟩
  have big : 1800*M+2 ≤ (1800*M+2)*(1800*M+2) := Nat.le_mul_of_pos_left _ (by omega)
  have n2 : 2 ≤ n := by omega
  constructor
  · have l := general_lower n k n2 w0 a2
    rw [a3] at l
    have x := Nat.mul_le_mul_left (k+1) (show n ≤ 3*((n+2+2)/3) by omega)
    rw [Nat.mul_left_comm, Nat.mul_comm (k+1) n] at x
    omega
  · rw [Nat.add_mul, Nat.one_mul]
    generalize ht : k + 1 = t at *
    have t1 : 1800*M + 2 ≤ t := by omega
    -- M n and M t are small against n t
    have y1 : 1800*(M*n) ≤ n*t := by
      have := Nat.mul_le_mul_left n (show 1800*M ≤ t by omega)
      have e : n*(1800*M) = 1800*(M*n) := by ac_rfl
      omega
    have y2 : 1800*(M*t) ≤ n*t := by
      have := Nat.mul_le_mul_right t (show 1800*M ≤ n by omega)
      rwa [Nat.mul_assoc] at this
    cases cap with
    | none =>
      obtain ⟨w, w1, w2⟩ := general_upper n k n2
      rw [ht] at w2
      have := a4 w trivial w1
      have z := Nat.mul_le_mul_left M (show 6*m ≤ n*t + 144*t + 234*n + 1404 by omega)
      have y3 : M*1404 ≤ 1404*(M*n) := by
        rw [Nat.mul_comm M 1404]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      have e1 : M*(144*t) = 144*(M*t) := by ac_rfl
      have e2 : M*(234*n) = 234*(M*n) := by ac_rfl
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, e1, e2] at z
      omega
    | some b =>
      have f := (general_feasible n k b n2).1 ⟨w0, a1, a2⟩
      obtain ⟨s, s1, w, w1, w2, w3⟩ := general_upper_capped n k b n2 f
      rw [ht] at w3
      have := a4 w w1 w2
      have z := Nat.mul_le_mul_left M (show 6*m ≤ n*t + 240*n + 480*(t*s) by omega)
      have y3 : 1800*(M*(t*s)) ≤ n*t := by
        have q : 1800*M*s ≤ n := by
          by_cases c : 1800*M ≤ s
          · exact Nat.le_trans (Nat.mul_le_mul_right s c) s1
          · refine Nat.le_trans (Nat.mul_le_mul (show 1800*M ≤ 1800*M+2 by omega)
              (show s ≤ 1800*M+2 by omega)) hn
        have := Nat.mul_le_mul_right t q
        have e : 1800*M*s*t = 1800*(M*(t*s)) := by ac_rfl
        omega
      have e1 : M*(240*n) = 240*(M*n) := by ac_rfl
      have e2 : M*(480*(t*s)) = 480*(M*(t*s)) := by ac_rfl
      rw [Nat.mul_add, Nat.mul_add, e1, e2] at z
      omega

end Pmu
