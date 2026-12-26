/- One slab: rows a+1..a+L, some full rows and wide patches of columns (Section 10). -/
import Pmu.Window
namespace Pmu

variable {n : Nat} {F : Nat → Nat → Prop}

/-- the full rows of the slab are first+1 .. first+height -/
def first (a : Nat) : Nat := max 2 a
def height (L : Nat) : Nat := (L+1)/2 + 2
def Full (a L i : Nat) : Prop := first a < i ∧ i ≤ first a + height L

/-- columns within 8L of a side column or of a column within two of a diagonal in some slab row -/
def Patch (n a L j : Nat) : Prop :=
  j ≤ 8*L + 1 ∨ n ≤ j + 8*L ∨ (a + 1 ≤ j + 2 + 8*L ∧ j ≤ a + L + 2 + 8*L) ∨
  (n + 1 ≤ j + 2 + 8*L + (a + L) ∧ j + (a + 1) ≤ n + 1 + 2 + 8*L)

/-- the sites used in the slab -/
def Sens (n a L i j : Nat) : Prop := (a < i ∧ i ≤ a + L) ∧ (Full a L i ∨ Patch n a L j)

/-- band sites of row i in a region -/
noncomputable def hit (n : Nat) (F Q : Nat → Nat → Prop) (i : Nat) : Nat :=
  sm n fun j => on (Q i j ∧ Band n F i j) 1

theorem sm_sub (d h : Nat) {L : Nat} (g : Nat → Nat) (l : d + h ≤ L) :
    sm h (fun i => g (d+i)) ≤ sm L g := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [sm_split, sm_split]; omega

theorem sm_pairs (g : Nat → Nat) (k : Nat) (h : ∀ i, i < k → 1 ≤ g (2*i+1) + g (2*i+2)) :
    k ≤ sm (2*k) g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := ih fun i a => h i (by omega)
    have := h k (by omega)
    show _ ≤ sm (2*k) g + g (2*k+1) + g (2*k+2)
    omega

theorem Fort.slab (h : Fort n F) {a L : Nat} (h40 : 40 ≤ L) (h12 : 12*L ≤ n) (hL : a + L ≤ n) :
    (∀ i j, a < i → i ≤ a + L → Band n F i j → Sens n a L i j) ∨
    3*L + 2 ≤ sm L fun i => hit n F (Sens n a L) (a+i) := by
  by_cases all : ∀ i j, a < i → i ≤ a + L → Band n F i j → Sens n a L i j
  · exact Or.inl all
  refine Or.inr ?_
  have ⟨y0, x0, a1, a2, b0, ns⟩ : ∃ i j, a < i ∧ i ≤ a + L ∧ Band n F i j ∧ ¬Sens n a L i j :=
    Classical.byContradiction fun no => all fun i j p q r =>
      Classical.byContradiction fun s => no ⟨i, j, p, q, r, s⟩
  have hf : first a = a ∨ first a = a + 1 ∨ first a = a + 2 := by unfold first; omega
  have hf2 : 2 ≤ first a := by unfold first; omega
  have hh : L + 4 ≤ 2 * height L ∧ 2 * height L ≤ L + 5 := by unfold height; omega
  have ⟨d, hd, hd2⟩ : ∃ d, first a = a + d ∧ d ≤ 2 := by
    rcases hf with e | e | e
    · exact ⟨0, e, by omega⟩
    · exact ⟨1, e, by omega⟩
    · exact ⟨2, e, by omega⟩
  by_cases mk : ∃ y x, Full a L y ∧ Band n F y x ∧ Marked n y x
  · -- a marked hit on the full rows
    obtain ⟨y, x, fy, b, m⟩ := mk
    unfold Full at fy
    have bx := b.1
    have bx0 := b0.1
    have near : ∀ i j, a < i → i ≤ a + L → x ≤ j + 5*L → j ≤ x + 5*L → 1 ≤ j → j ≤ n →
        Sens n a L i j := fun i j p q r s _ _ => by
      refine ⟨⟨p, q⟩, Or.inr ?_⟩
      unfold Marked at m; unfold Patch; omega
    have far : x0 + 8*L < x ∨ x + 8*L < x0 := by
      refine Classical.byContradiction fun no => ns ⟨⟨a1, a2⟩, Or.inr ?_⟩
      unfold Marked at m; unfold Patch; omega
    -- hits outside the window on the full rows
    let out : Nat → Nat := fun i =>
      sm n fun j => on (Full a L i ∧ ¬(x ≤ j + 5*L ∧ j ≤ x + 5*L) ∧ Band n F i j) 1
    have w := h.window h40 h12 hL b (by omega) (by omega)
    have o8 : 8 ≤ sm L fun i => out (a+i) := by
      refine Nat.le_trans (sm_pairs (fun i => out (a+(d+i))) 8 fun i hi => ?_)
        (sm_sub d 16 (fun i => out (a+i)) (by omega))
      obtain ⟨c, f, c1, c2⟩ := h.pairNear hL b0 a1 a2 (j := a+(d+(2*i+1))) (by omega) (by omega)
      have e : a+(d+(2*i+1))+1 = a+(d+(2*i+2)) := by omega
      rw [e] at f
      rcases f with f | f
      · have : 1 ≤ out (a+(d+(2*i+1))) := on_list [c] (by simp) (by
          have := (h.inside f)
          simpa using ⟨by omega, by omega, by unfold Full; omega, by omega, h.bSelf f⟩)
        exact Nat.le_trans this (Nat.le_add_right _ _)
      · have : 1 ≤ out (a+(d+(2*i+2))) := on_list [c] (by simp) (by
          have := (h.inside f)
          simpa using ⟨by omega, by omega, by unfold Full; omega, by omega, h.bSelf f⟩)
        exact Nat.le_trans this (Nat.le_add_left _ _)
    have both : sm L (fun i => cw n F x (5*L) (a+i)) + sm L (fun i => out (a+i)) ≤
        sm L fun i => hit n F (Sens n a L) (a+i) := by
      rw [← sm_add]
      refine sm_le fun i i1 i2 => ?_
      show sm n _ + sm n _ ≤ sm n _
      rw [← sm_add]
      refine sm_le fun j j1 j2 => ?_
      by_cases bb : Band n F (a+i) j
      · by_cases win : x ≤ j + 5*L ∧ j ≤ x + 5*L
        · rw [on_pos ⟨win, bb⟩, on_neg (fun q => q.2.1 win),
            on_pos ⟨near _ _ (by omega) (by omega) win.1 win.2 j1 j2, bb⟩]
          exact Nat.le_refl _
        · rw [on_neg (fun q => win q.1), Nat.zero_add]
          exact on_mono (fun q => ⟨⟨⟨by omega, by omega⟩, Or.inl q.1⟩, bb⟩) 1
      · rw [on_neg (fun q => bb q.2), on_neg (fun q => bb q.2.2)]; exact Nat.zero_le _
    omega
  · have p := h.plain (l := first a) (L := height L) (by omega) fun i j i1 i2 b m =>
      mk ⟨i, j, ⟨i1, i2⟩, b, m⟩
    have : sm (height L) (fun i => rc n F (first a+i)) ≤
        sm L fun i => hit n F (Sens n a L) (a+i) := by
      refine Nat.le_trans (sm_le fun i i1 i2 => ?_)
        (sm_sub d (height L) (fun i => hit n F (Sens n a L) (a+i)) (by omega))
      rw [hd, Nat.add_assoc]
      refine sm_le fun j _ _ => on_mono (fun b => ⟨⟨⟨by omega, by omega⟩, Or.inl ?_⟩, b⟩) 1
      unfold Full; omega
    omega

theorem on_or (P Q : Prop) (v : Nat) : on (P ∨ Q) v ≤ on P v + on Q v := by
  by_cases p : P
  · rw [on_pos (Or.inl p), on_pos p]; exact Nat.le_add_right _ _
  · by_cases q : Q
    · rw [on_pos (Or.inr q), on_pos q]; exact Nat.le_add_left _ _
    · rw [on_neg (fun h => h.elim p q)]; exact Nat.zero_le _

end Pmu
