/- Sides 2 and 3, uniqueness of the minimum, and the concrete placements printed in the paper. -/
import Pmu.Main
namespace Pmu

/-- the minimum is one number, so every other formula is refuted -/
theorem IsMinimum.unique {n k : Nat} {cap : Option Nat} {m m' : Nat} (h : IsMinimum n k cap m)
    (h' : IsMinimum n k cap m') : m = m' := by
  obtain ⟨⟨w, a, b, c⟩, l⟩ := h
  obtain ⟨⟨w', a', b', c'⟩, l'⟩ := h'
  have := l w' a' b'
  have := l' w a b
  omega

/-- one site from which the grid of side 2 or 3 is observed: row 1, column 2 -/
theorem board2 : IsBoard 2 394752 := by unfold IsBoard; decide +kernel
theorem board3 : IsBoard 3 235802112 := by unfold IsBoard; decide +kernel
theorem single2 : verify 394752 1 [(10, 0)] 0 0 = true := by decide +kernel
theorem single3 : verify 235802112 1 [(10, 0)] 0 0 = true := by decide +kernel

theorem single_site {n full : Nat} (hn : 2 ≤ n) (hb : IsBoard n full)
    (hv : verify full 1 [(10, 0)] 0 0 = true) (k : Nat) :
    IsMinimum n k none (k+1) ∨ 4 ≤ n := by
  by_cases n4 : 4 ≤ n
  · exact Or.inr n4
  refine Or.inl ⟨⟨installed (fun _ => (⟨0, by omega⟩, ⟨1, by omega⟩)) (k+1), trivial, ?_,
    total_installed _ _⟩, fun w _ ht => ?_⟩
  · rw [tolerates_iff]
    intro F hF
    have h := verify_sound hb hF [(10, 0)] (by simp; omega) 0 0 (fun _ _ _ => Nat.zero_testBit _) hv 1
    have b : Band n F 1 2 := Classical.byContradiction fun c => by
      have h : 1 ≤ 0 + (on (Band n F 1 2) 1 + 0) := h
      rw [on_neg c] at h; omega
    rw [mass_installed]
    show _ ≤ su (k+1) fun _ => on (Band n F 1 2) 1
    rw [on_pos b]; unfold su; rw [sm_const, Nat.mul_one]; exact Nat.le_refl _
  · have := general_lower n k hn w ht
    have e : (n+2+2)/3 = 2 := by omega
    rw [e] at this; omega

/-- On sides two and three k+1 devices are necessary and sufficient. -/
theorem two (k : Nat) : IsMinimum 2 k none (k+1) :=
  (single_site (by decide) board2 single2 k).resolve_right (by decide)
theorem three (k : Nat) : IsMinimum 3 k none (k+1) :=
  (single_site (by decide) board3 single3 k).resolve_right (by decide)

/-- one device on each site of a list (row and column from 1, as printed) -/
def sitesOf (l : List (Nat × Nat)) : Load 6 := fun x =>
  if (x.1.val+1, x.2.val+1) ∈ l then 1 else 0

def eight : List (Nat × Nat) := [(1,2), (1,5), (2,1), (2,4), (3,3), (2,3), (2,6), (3,4)]

theorem eight_eq : ∀ i, ∀ a : i < 6, ∀ j, ∀ b : j < 6,
    installed (layered sites6 16 12 1) 8 (⟨i, a⟩, ⟨j, b⟩) = sitesOf eight (⟨i, a⟩, ⟨j, b⟩) := by
  decide +kernel
theorem ten_eq : ∀ i, ∀ a : i < 6, ∀ j, ∀ b : j < 6,
    installed (layered sites6 16 12 1) 10 (⟨i, a⟩, ⟨j, b⟩) =
      sitesOf (eight ++ [(2,2), (4,3)]) (⟨i, a⟩, ⟨j, b⟩) := by
  decide +kernel

/-- the eight sites of the README tolerate four failures, … -/
theorem eight_sites : Tolerates 4 (sitesOf eight) := by
  have e : installed (layered sites6 16 12 1) 8 = sitesOf eight :=
    funext fun x => eight_eq _ x.1.isLt _ x.2.isLt
  rw [← e]; exact (order6_cap 1 4 (by decide)).2
/-- … and with (2,2) and (4,3) five. -/
theorem ten_sites : Tolerates 5 (sitesOf (eight ++ [(2,2), (4,3)])) := by
  have e : installed (layered sites6 16 12 1) 10 = sitesOf (eight ++ [(2,2), (4,3)]) :=
    funext fun x => ten_eq _ x.1.isLt _ x.2.isLt
  rw [← e]; exact (order6_cap 1 5 (by decide)).2

/-- Devices on (3,2), (4,4), (2,6) alone do not observe the six by six grid (Section 3). -/
theorem triple_fails : ¬∀ x : Site 6,
    Observed (fun y => (y.1.val+1, y.2.val+1) ∈ [(3,2), (4,4), (2,6)]) x := by
  intro h
  have t : FortTest 6 6795265865550848 := by decide +kernel
  have hF := fort_of_test (by decide) t
  obtain ⟨i, j, f⟩ := hF.some
  have b := hF.inside f
  refine fort_dark hF ?_ (h (⟨i-1, by omega⟩, ⟨j-1, by omega⟩)) ?_
  · intro x hx hb
    have hb := band_bandB hb
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] at hb <;> revert hb <;> decide +kernel
  · show FM _ (i-1+1) (j-1+1)
    rw [Nat.sub_add_cancel b.1, Nat.sub_add_cancel b.2.2.1]; exact f

end Pmu
