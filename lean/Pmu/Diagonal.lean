/- Reflected diagonals: the general lower bound and the necessary capacity. -/
import Pmu.Fort
namespace Pmu

/-- the sites carrying the label k: |i-j| = k, i+j = k or i+j = 2(n+1)-k -/
def Diag (n k i j : Nat) : Prop :=
  (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) ∧ (i = j + k ∨ j = i + k ∨ i + j = k ∨ i + j + k = 2*n+2)

theorem diag_fort {n k : Nat} (hn : 2 ≤ n) (hk : k ≤ n+1) : Fort n (Diag n k) := by
  refine ⟨fun h => h.1, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases a : k + 1 ≤ n
    · exact ⟨k+1, 1, by unfold Diag; omega⟩
    · by_cases b : k = n
      · exact ⟨1, n-1, by unfold Diag; omega⟩
      · exact ⟨1, n, by unfold Diag; omega⟩
  all_goals
    intro i j a b c d f g
    unfold Diag at *
    omega

/-- at most one multiple of three lies within distance one of a -/
theorem one_near (a v M : Nat) :
    sm M (fun m => on (a ≤ 3*(m-1) + 1 ∧ 3*(m-1) ≤ a + 1) v) ≤ v := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    simp only [sm]
    by_cases h : a ≤ 3*(M+1-1) + 1 ∧ 3*(M+1-1) ≤ a + 1
    · rw [on_pos h, sm_congr (g := fun _ => 0), sm_zero]; omega
      intro i _ _; exact on_neg (by omega) _
    · rw [on_neg h]; omega

theorem label_twice {n : Nat} (M i j v : Nat) (hM : M ≤ (n+1)/3+1) :
    sm M (fun m => on (Band n (Diag n (3*(m-1))) i j) v) ≤ 2 * v := by
  have h1 := one_near ((i-j)+(j-i)) v M
  have h2 := one_near (min (i+j) (2*n+2-i-j)) v M
  have : sm M (fun m => on (Band n (Diag n (3*(m-1))) i j) v) ≤ sm M (fun m =>
      on ((i-j)+(j-i) ≤ 3*(m-1) + 1 ∧ 3*(m-1) ≤ (i-j)+(j-i) + 1) v +
      on (min (i+j) (2*n+2-i-j) ≤ 3*(m-1) + 1 ∧ 3*(m-1) ≤ min (i+j) (2*n+2-i-j) + 1) v) := by
    refine sm_le fun m _ _ => ?_
    by_cases b : Band n (Diag n (3*(m-1))) i j
    · rw [on_pos b]
      by_cases c : (i-j)+(j-i) ≤ 3*(m-1) + 1 ∧ 3*(m-1) ≤ (i-j)+(j-i) + 1
      · rw [on_pos c]; omega
      · have d : min (i+j) (2*n+2-i-j) ≤ 3*(m-1) + 1 ∧ 3*(m-1) ≤ min (i+j) (2*n+2-i-j) + 1 := by
          unfold Band Diag at b; omega
        rw [on_pos d]; omega
    · rw [on_neg b]; exact Nat.zero_le _
  rw [sm_add] at this
  omega

/-- the general lower bound; (n+1)/3+1 is ⌈(n+2)/3⌉ -/
theorem lower_general {n k : Nat} (hn : 2 ≤ n) {w : Load n} (h : Tolerates k w) :
    (k+1) * ((n+1)/3+1) ≤ 2 * total w := by
  rw [tolerates_iff] at h
  have h1 : ((n+1)/3+1) * (k+1) ≤
      sm ((n+1)/3+1) fun m => mass n (ext w) (Band n (Diag n (3*(m-1)))) := by
    rw [← sm_const]
    exact sm_le fun m _ _ => h _ (diag_fort hn (by omega))
  rw [Nat.mul_comm]
  refine Nat.le_trans h1 ?_
  unfold mass
  rw [tot_swap, total_eq, ← tot_mul]
  exact tot_le fun i j _ _ _ _ => label_twice _ _ _ _ (Nat.le_refl _)

/-- m consecutive columns hold at most m*v -/
theorem sm_interval (n l m v : Nat) : sm n (fun j => on (l ≤ j ∧ j < l + m) v) ≤ m * v := by
  suffices h : sm n (fun j => on (l ≤ j ∧ j < l + m) v) ≤ (min m (n+1-l)) * v from
    Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [sm]
    by_cases h : l ≤ n+1 ∧ n+1 < l + m
    · rw [on_pos h]
      have e : min m (n+1+1-l) = min m (n+1-l) + 1 := by omega
      rw [e, Nat.succ_mul]; omega
    · rw [on_neg h]
      exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by omega))

/-- the band of the main diagonal has only 3n-2 sites -/
theorem cap_general {n k b : Nat} (hn : 2 ≤ n) {w : Load n} (h : Tolerates k w)
    (hb : ∀ x, w x ≤ b) : k + 1 ≤ (3*n-2) * b := by
  rw [tolerates_iff] at h
  have h1 := h _ (diag_fort hn (Nat.zero_le _))
  have eb : ∀ i j, ext w i j ≤ b := fun i j => by
    unfold ext; split
    · exact hb _
    · exact Nat.zero_le _
  have h2 : mass n (ext w) (Band n (Diag n 0)) + 2*b ≤ n * (3*b) := by
    have e1 := sm_delta (n := n) (a := 1) (by omega) (by omega) fun _ => b
    have e2 := sm_delta (n := n) (a := n) (by omega) (by omega) fun _ => b
    have : 2*b = sm n (fun i => on (i = 1) b) + sm n fun i => on (i = n) b := by
      rw [e1, e2]; omega
    rw [this, ← sm_const]
    unfold mass tot
    rw [← sm_add, ← sm_add]
    refine sm_le fun i i1 i2 => ?_
    have row : ∀ l m, (∀ j, Band n (Diag n 0) i j → l ≤ j ∧ j < l + m) →
        (sm n fun j => on (Band n (Diag n 0) i j) (ext w i j)) ≤ m * b := fun l m hl =>
      Nat.le_trans (sm_le fun j _ _ => Nat.le_trans (on_le_on fun _ => eb i j)
        (on_mono (hl j) b)) (sm_interval n l m b)
    show (sm n fun j => on (Band n (Diag n 0) i j) (ext w i j)) + (on (i = 1) b + on (i = n) b) ≤ 3*b
    by_cases a : i = 1
    · have := row 1 2 fun j g => by unfold Band Diag at g; omega
      rw [on_pos a, on_neg (by omega)]; omega
    · by_cases c : i = n
      · have := row (n-1) 2 fun j g => by unfold Band Diag at g; omega
        rw [on_neg a, on_pos c]; omega
      · have := row (i-1) 3 fun j g => by unfold Band Diag at g; omega
        rw [on_neg a, on_neg c]; omega
  have e : n * (3*b) = (3*n-2)*b + 2*b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), ← Nat.mul_assoc, Nat.mul_comm n 3]
  omega

end Pmu
