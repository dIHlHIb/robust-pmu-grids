/- Lower bounds on a small board from explicit forts, given as bit masks (site 8i+j). -/
import Pmu.Fort
namespace Pmu

def FM (M : Nat) (i j : Nat) : Prop := i < 8 ∧ j < 8 ∧ M.testBit (8*i+j) = true

def bitB (M i j : Nat) : Bool := Nat.blt i 8 && Nat.blt j 8 && M.testBit (8*i+j)

theorem bitB_iff (M i j : Nat) : bitB M i j = true ↔ FM M i j := by
  simp only [bitB, FM, Bool.and_eq_true, Nat.blt_eq, and_assoc]

/-- the fort property as a test on all sites -/
def FortTest (n M : Nat) : Prop :=
  (¬∀ i, i < 8 → ∀ j, j < 8 → bitB M i j = false) ∧
  ∀ i, i < 8 → ∀ j, j < 8 →
    (bitB M i j = true → 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) ∧
    (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n → bitB M i j = false →
      (bitB M (i-1) j).toNat + (bitB M (i+1) j).toNat + (bitB M i (j-1)).toNat
        + (bitB M i (j+1)).toNat ≠ 1)

theorem fort_of_test {n M : Nat} (hn : n ≤ 6) (h : FortTest n M) : Fort n (FM M) := by
  obtain ⟨h0, h⟩ := h
  have ⟨i, j, s⟩ : ∃ i j, bitB M i j = true := Classical.byContradiction fun c =>
    h0 fun i _ j _ => Bool.eq_false_iff.mpr fun e => c ⟨i, j, e⟩
  have key : ∀ {i j}, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ¬FM M i j →
      (bitB M (i-1) j).toNat + (bitB M (i+1) j).toNat + (bitB M i (j-1)).toNat
        + (bitB M i (j+1)).toNat ≠ 1 := fun a b c d f =>
    (h _ (by omega) _ (by omega)).2 ⟨a, b, c, d⟩
      (by rw [← bitB_iff] at f; exact Bool.eq_false_iff.mpr f)
  refine ⟨fun {i j} f => (h i f.1 j f.2.1).1 ((bitB_iff _ _ _).2 f), ⟨i, j, (bitB_iff _ _ _).1 s⟩,
    ?_, ?_, ?_, ?_⟩
  all_goals
    intro i j a b c d f g
    have k := key a b c d f
    simp only [← bitB_iff] at g ⊢
    rw [g] at k
    revert k
    cases bitB M (i-1) j <;> cases bitB M (i+1) j <;> cases bitB M i (j-1) <;>
      cases bitB M i (j+1) <;> simp

def bandB (_n M i j : Nat) : Bool :=
  bitB M i j || bitB M (i-1) j || bitB M (i+1) j || bitB M i (j-1) || bitB M i (j+1)

theorem band_bandB {n M i j : Nat} (h : Band n (FM M) i j) : bandB n M i j = true := by
  have h := h.2
  simp only [← bitB_iff] at h
  simp only [bandB, Bool.or_eq_true]
  rcases h with h | h | h | h | h <;> simp [h]

theorem on_band_le (n M i j v : Nat) : on (Band n (FM M) i j) v ≤ (bandB n M i j).toNat * v := by
  by_cases h : Band n (FM M) i j
  · rw [on_pos h, band_bandB h]; simp
  · rw [on_neg h]; exact Nat.zero_le _

theorem sum_forts {n k : Nat} {w : Nat → Nat → Nat} (Ms : List Nat)
    (h : ∀ M ∈ Ms, k + 1 ≤ mass n w (Band n (FM M))) :
    Ms.length * (k+1) ≤ tot n fun i j => (Ms.map fun M => (bandB n M i j).toNat).sum * w i j := by
  induction Ms with
  | nil => simp
  | cons M Ms ih =>
    have h1 := h M List.mem_cons_self
    have h2 := ih fun M hM => h M (List.mem_cons_of_mem _ hM)
    have h3 : mass n w (Band n (FM M)) ≤ tot n fun i j => (bandB n M i j).toNat * w i j :=
      tot_le fun i j _ _ _ _ => on_band_le _ _ _ _ _
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, List.length_cons]
    rw [tot_add]; omega

/-- m forts such that every site lies in at most c bands -/
theorem lower_cover {n k : Nat} (hn : n ≤ 6) (Ms : List Nat) (c : Nat)
    (h1 : ∀ M ∈ Ms, FortTest n M)
    (h2 : ∀ i, i < 8 → ∀ j, j < 8 → (Ms.map fun M => (bandB n M i j).toNat).sum ≤ c)
    {w : Load n} (h : Tolerates k w) : Ms.length * (k+1) ≤ c * total w := by
  rw [tolerates_iff] at h
  refine Nat.le_trans (sum_forts Ms fun M hM => h _ (fort_of_test hn (h1 M hM))) ?_
  rw [total_eq, ← tot_mul]
  exact tot_le fun i j a b c d => Nat.mul_le_mul_right _ (h2 i (by omega) j (by omega))

theorem ext_le {n b : Nat} {w : Load n} (h : ∀ x, w x ≤ b) (i j : Nat) : ext w i j ≤ b := by
  unfold ext; split
  · exact h _
  · exact Nat.zero_le _

/-- the diagonal has only c sites in its band -/
theorem cap_needed {n k b : Nat} (hn : n ≤ 6) (M c : Nat) (h1 : FortTest n M)
    (h2 : (tot n fun i j => (bandB n M i j).toNat) = c)
    {w : Load n} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) : k + 1 ≤ c * b := by
  rw [tolerates_iff] at h
  refine Nat.le_trans (h _ (fort_of_test hn h1)) ?_
  rw [← h2, Nat.mul_comm, ← tot_mul]
  refine tot_le fun i j _ _ _ _ => Nat.le_trans (on_band_le _ _ _ _ _) ?_
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (ext_le hb i j)

/-- two forts whose bands share only d sites -/
theorem lower_overlap {n k b : Nat} (hn : n ≤ 6) (M N d : Nat) (h1 : FortTest n M)
    (h2 : FortTest n N) (h3 : (tot n fun i j => (bandB n M i j && bandB n N i j).toNat) = d)
    {w : Load n} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) : 2 * (k + 1) ≤ total w + d * b := by
  rw [tolerates_iff] at h
  have a := h _ (fort_of_test hn h1)
  have a' := h _ (fort_of_test hn h2)
  have : mass n (ext w) (Band n (FM M)) + mass n (ext w) (Band n (FM N)) ≤ total w + d * b := by
    rw [total_eq, ← h3, Nat.mul_comm _ b, ← tot_mul, ← tot_add]
    unfold mass
    rw [← tot_add]
    refine tot_le fun i j _ _ _ _ => ?_
    have := ext_le hb i j
    refine Nat.le_trans (Nat.add_le_add (on_band_le _ _ _ _ _) (on_band_le _ _ _ _ _)) ?_
    cases bandB n M i j <;> cases bandB n N i j <;> simp <;> omega
  omega

instance (n M : Nat) : Decidable (FortTest n M) :=
  have (i j : Nat) : Decidable ((bitB M i j = true → 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) ∧
    (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n → bitB M i j = false →
      (bitB M (i-1) j).toNat + (bitB M (i+1) j).toNat + (bitB M i (j-1)).toNat
        + (bitB M i (j+1)).toNat ≠ 1)) := inferInstance
  inferInstanceAs (Decidable (_ ∧ _))

def forts4 : List Nat := [111937721856, 94523890176, 68853957120, 8657571840]
def diag4 : Nat := 68853957120
def anti4 : Nat := 8657571840

def forts5 : List Nat := [59519659030016, 35253226045952, 2216338399232]
def diag5 : Nat := 35253226045952
def anti5 : Nat := 2216338399232

def forts6 : List Nat := [29348174034507264, 6230107798923264, 22527086859127296, 2832489123434496, 18049651735527936, 18049651735527936, 567382630219776, 567382630219776]
def diag6 : Nat := 18049651735527936
def anti6 : Nat := 567382630219776

theorem low4 {k : Nat} {w : Load 4} (h : Tolerates k w) : 4 * (k+1) ≤ 3 * total w :=
  lower_cover (by decide) forts4 3 (by decide +kernel) (by decide +kernel) h
theorem cap4 {k b : Nat} {w : Load 4} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) :
    k + 1 ≤ 10 * b :=
  cap_needed (by decide) diag4 10 (by decide +kernel) (by decide +kernel) h hb
theorem ovl4 {k b : Nat} {w : Load 4} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) :
    2 * (k + 1) ≤ total w + 4 * b :=
  lower_overlap (by decide) diag4 anti4 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h hb

theorem low5 {k : Nat} {w : Load 5} (h : Tolerates k w) : 3 * (k+1) ≤ 2 * total w :=
  lower_cover (by decide) forts5 2 (by decide +kernel) (by decide +kernel) h
theorem cap5 {k b : Nat} {w : Load 5} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) :
    k + 1 ≤ 13 * b :=
  cap_needed (by decide) diag5 13 (by decide +kernel) (by decide +kernel) h hb
theorem ovl5 {k b : Nat} {w : Load 5} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) :
    2 * (k + 1) ≤ total w + 5 * b :=
  lower_overlap (by decide) diag5 anti5 5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h hb

theorem low6 {k : Nat} {w : Load 6} (h : Tolerates k w) : 8 * (k+1) ≤ 5 * total w :=
  lower_cover (by decide) forts6 5 (by decide +kernel) (by decide +kernel) h
theorem cap6 {k b : Nat} {w : Load 6} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) :
    k + 1 ≤ 16 * b :=
  cap_needed (by decide) diag6 16 (by decide +kernel) (by decide +kernel) h hb
theorem ovl6 {k b : Nat} {w : Load 6} (h : Tolerates k w) (hb : ∀ x, w x ≤ b) :
    2 * (k + 1) ≤ total w + 4 * b :=
  lower_overlap (by decide) diag6 anti6 4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h hb

end Pmu
