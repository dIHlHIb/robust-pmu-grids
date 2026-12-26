/- The exact values on sides 4, 5 and 6, for every number k of failures and every capacity. -/
import Pmu.Lower
import Pmu.Order
namespace Pmu

/-! ### Side 4 -/

/-- the minimum on side 4 for k failures -/
def cost4 (k : Nat) : Option Nat → Nat
  | none => (4*(k+1)+2)/3
  | some b => max ((4*(k+1)+2)/3) (2*(k+1) - 4*b)

/-- the numbers of failures that can be tolerated at all on side 4 -/
def Feasible4 (k : Nat) : Option Nat → Prop
  | none => True
  | some b => k + 1 ≤ 10*b

def sites4 : Nat → Site 4 := siteAt 4 (by decide) list4

theorem miles4 : ∀ t, t < 11 → t ≤ miles 10 list4 (max ((4*t+2)/3) (2*t-4)) := by
  decide +kernel
theorem once4 : ∀ i, i < 4 → ∀ j, j < 4 → ∀ h : i < 4 ∧ j < 4,
    installed sites4 (8+8) (⟨i, h.1⟩, ⟨j, h.2⟩) ≤ 1 := by decide +kernel

theorem layer4 {F : Nat → Nat → Prop} (hF : Fort 4 F) (t : Nat) (ht : t ≤ 10) :
    t ≤ su (max ((4*t+2)/3) (2*t-4))
      fun i => on (Band 4 F ((sites4 i).1.val+1) ((sites4 i).2.val+1)) 1 := by
  have h := verify_sound board4 hF list4 good4 0 0 (fun _ _ _ => Nat.zero_testBit _) verify4
    (max ((4*t+2)/3) (2*t-4))
  have h2 := miles4 t (by omega)
  have l : list4.length = 16 := by decide
  rw [hits_su (by decide) _ _ (fun e he => (good4 e he).2) _ (by rw [l]; omega)] at h
  exact Nat.le_trans h2 (by rw [Nat.zero_add] at h; exact h)

theorem order4_cap (b k : Nat) (h : k + 1 ≤ 10*b) :
    Within (some b) (installed (layered sites4 8 8 b) (cost4 k (some b))) ∧
    Tolerates k (installed (layered sites4 8 8 b) (cost4 k (some b))) := by
  constructor
  · intro x
    refine layered_cap sites4 8 8 b (fun x => once4 _ x.1.isLt _ x.2.isLt ⟨x.1.isLt, x.2.isLt⟩) _ ?_ x
    unfold cost4; simp only; omega
  · rw [tolerates_iff]
    intro F hF
    rw [mass_installed]
    let g : Site 4 → Nat := fun x => on (Band 4 F (x.1.val+1) (x.2.val+1)) 1
    have hA : 6 ≤ su 8 fun i => g (sites4 i) := layer4 hF 6 (by decide)
    have hD : 10 ≤ su (8+8) fun i => g (sites4 i) := layer4 hF 10 (by decide)
    obtain ⟨h1, h2⟩ := layered_hits sites4 8 8 b 6 10 g hA hD
    show _ ≤ su _ fun i => g (layered sites4 8 8 b i)
    unfold cost4; simp only
    by_cases c : k + 1 ≤ 6*b
    · have e : max ((4*(k+1)+2)/3) (2*(k+1) - 4*b) =
          (k+1)/6*8 + max ((4*((k+1)%6)+2)/3) (2*((k+1)%6)-4) := by omega
      have := h1 ((k+1)/6) _ ((k+1)%6) (by omega) (by rw [← e]; omega) (layer4 hF _ (by omega))
      rw [e]; omega
    · obtain ⟨u, s, e1, s1, s2⟩ : ∃ u s, k + 1 = 6*b + (4*u + s) ∧ 1 ≤ s ∧ s ≤ 4 :=
        ⟨(k - 6*b)/4, (k - 6*b)%4 + 1, by omega, by omega, by omega⟩
      have e : max ((4*(k+1)+2)/3) (2*(k+1) - 4*b) = b*8 + (u*8 + 2*s) := by omega
      have e2 : max ((4*(6+s)+2)/3) (2*(6+s)-4) = 8 + 2*s := by omega
      have l := layer4 hF (6+s) (by omega)
      rw [e2] at l
      have := h2 u (2*s) (6+s) (by omega) (by omega) l
      rw [e]; omega

theorem order4_free (k : Nat) :
    Tolerates k (installed (fun i => sites4 (i % 8)) (cost4 k none)) := by
  rw [tolerates_iff]
  intro F hF
  rw [mass_installed]
  let g : Nat → Nat := fun i => on (Band 4 F ((sites4 i).1.val+1) ((sites4 i).2.val+1)) 1
  have hA : 6 ≤ su 8 g := layer4 hF 6 (by decide)
  have hr := layer4 hF ((k+1)%6) (by omega)
  have e : cost4 k none =
      (k+1)/6*8 + max ((4*((k+1)%6)+2)/3) (2*((k+1)%6)-4) := by
    show (4*(k+1)+2)/3 = _
    omega
  show _ ≤ su _ fun i => g (i % 8)
  rw [e, su_period 8 g _ _ (by omega)]
  have := Nat.mul_le_mul_left ((k+1)/6) hA
  show _ ≤ _ + su _ g
  have hr : _ ≤ su _ g := hr
  omega

/-- one installation order is optimal for all k at once -/
theorem order4 (cap : Option Nat) : ∃ s : Nat → Site 4, ∀ k, Feasible4 k cap →
    Within cap (installed s (cost4 k cap)) ∧ Tolerates k (installed s (cost4 k cap)) := by
  cases cap with
  | none => exact ⟨_, fun k _ => ⟨trivial, order4_free k⟩⟩
  | some b => exact ⟨_, fun k h => order4_cap b k h⟩

theorem exact4 (k : Nat) (cap : Option Nat) (h : Feasible4 k cap) :
    IsMinimum 4 k cap (cost4 k cap) := by
  obtain ⟨s, hs⟩ := order4 cap
  refine ⟨⟨_, (hs k h).1, (hs k h).2, total_installed _ _⟩, fun w hw ht => ?_⟩
  have l := low4 ht
  cases cap with
  | none => unfold cost4; simp only; omega
  | some b =>
    have := ovl4 ht hw
    unfold cost4; simp only; omega

theorem feasible4 (k : Nat) (cap : Option Nat) :
    (∃ w : Load 4, Within cap w ∧ Tolerates k w) ↔ Feasible4 k cap := by
  refine ⟨fun ⟨w, hw, ht⟩ => ?_, fun h => ?_⟩
  · cases cap with
    | none => trivial
    | some b => exact cap4 ht hw
  · obtain ⟨w, a, b, _⟩ := (exact4 k cap h).1
    exact ⟨w, a, b⟩

/-! ### Side 5 -/

/-- the minimum on side 5 for k failures -/
def cost5 (k : Nat) : Option Nat → Nat
  | none => (3*(k+1)+1)/2
  | some b => max ((3*(k+1)+1)/2) (2*(k+1) - 5*b)

/-- the numbers of failures that can be tolerated at all on side 5 -/
def Feasible5 (k : Nat) : Option Nat → Prop
  | none => True
  | some b => k + 1 ≤ 13*b

def sites5 : Nat → Site 5 := siteAt 5 (by decide) list5

theorem miles5 : ∀ t, t < 14 → t ≤ miles 13 list5 (max ((3*t+1)/2) (2*t-5)) := by
  decide +kernel
theorem once5 : ∀ i, i < 5 → ∀ j, j < 5 → ∀ h : i < 5 ∧ j < 5,
    installed sites5 (15+6) (⟨i, h.1⟩, ⟨j, h.2⟩) ≤ 1 := by decide +kernel

theorem layer5 {F : Nat → Nat → Prop} (hF : Fort 5 F) (t : Nat) (ht : t ≤ 13) :
    t ≤ su (max ((3*t+1)/2) (2*t-5))
      fun i => on (Band 5 F ((sites5 i).1.val+1) ((sites5 i).2.val+1)) 1 := by
  have h := verify_sound board5 hF list5 good5 0 0 (fun _ _ _ => Nat.zero_testBit _) verify5
    (max ((3*t+1)/2) (2*t-5))
  have h2 := miles5 t (by omega)
  have l : list5.length = 21 := by decide
  rw [hits_su (by decide) _ _ (fun e he => (good5 e he).2) _ (by rw [l]; omega)] at h
  exact Nat.le_trans h2 (by rw [Nat.zero_add] at h; exact h)

theorem order5_cap (b k : Nat) (h : k + 1 ≤ 13*b) :
    Within (some b) (installed (layered sites5 15 6 b) (cost5 k (some b))) ∧
    Tolerates k (installed (layered sites5 15 6 b) (cost5 k (some b))) := by
  constructor
  · intro x
    refine layered_cap sites5 15 6 b (fun x => once5 _ x.1.isLt _ x.2.isLt ⟨x.1.isLt, x.2.isLt⟩) _ ?_ x
    unfold cost5; simp only; omega
  · rw [tolerates_iff]
    intro F hF
    rw [mass_installed]
    let g : Site 5 → Nat := fun x => on (Band 5 F (x.1.val+1) (x.2.val+1)) 1
    have hA : 10 ≤ su 15 fun i => g (sites5 i) := layer5 hF 10 (by decide)
    have hD : 13 ≤ su (15+6) fun i => g (sites5 i) := layer5 hF 13 (by decide)
    obtain ⟨h1, h2⟩ := layered_hits sites5 15 6 b 10 13 g hA hD
    show _ ≤ su _ fun i => g (layered sites5 15 6 b i)
    unfold cost5; simp only
    by_cases c : k + 1 ≤ 10*b
    · have e : max ((3*(k+1)+1)/2) (2*(k+1) - 5*b) =
          (k+1)/10*15 + max ((3*((k+1)%10)+1)/2) (2*((k+1)%10)-5) := by omega
      have := h1 ((k+1)/10) _ ((k+1)%10) (by omega) (by rw [← e]; omega) (layer5 hF _ (by omega))
      rw [e]; omega
    · obtain ⟨u, s, e1, s1, s2⟩ : ∃ u s, k + 1 = 10*b + (3*u + s) ∧ 1 ≤ s ∧ s ≤ 3 :=
        ⟨(k - 10*b)/3, (k - 10*b)%3 + 1, by omega, by omega, by omega⟩
      have e : max ((3*(k+1)+1)/2) (2*(k+1) - 5*b) = b*15 + (u*6 + 2*s) := by omega
      have e2 : max ((3*(10+s)+1)/2) (2*(10+s)-5) = 15 + 2*s := by omega
      have l := layer5 hF (10+s) (by omega)
      rw [e2] at l
      have := h2 u (2*s) (10+s) (by omega) (by omega) l
      rw [e]; omega

theorem order5_free (k : Nat) :
    Tolerates k (installed (fun i => sites5 (i % 15)) (cost5 k none)) := by
  rw [tolerates_iff]
  intro F hF
  rw [mass_installed]
  let g : Nat → Nat := fun i => on (Band 5 F ((sites5 i).1.val+1) ((sites5 i).2.val+1)) 1
  have hA : 10 ≤ su 15 g := layer5 hF 10 (by decide)
  have hr := layer5 hF ((k+1)%10) (by omega)
  have e : cost5 k none =
      (k+1)/10*15 + max ((3*((k+1)%10)+1)/2) (2*((k+1)%10)-5) := by
    show (3*(k+1)+1)/2 = _
    omega
  show _ ≤ su _ fun i => g (i % 15)
  rw [e, su_period 15 g _ _ (by omega)]
  have := Nat.mul_le_mul_left ((k+1)/10) hA
  show _ ≤ _ + su _ g
  have hr : _ ≤ su _ g := hr
  omega

/-- one installation order is optimal for all k at once -/
theorem order5 (cap : Option Nat) : ∃ s : Nat → Site 5, ∀ k, Feasible5 k cap →
    Within cap (installed s (cost5 k cap)) ∧ Tolerates k (installed s (cost5 k cap)) := by
  cases cap with
  | none => exact ⟨_, fun k _ => ⟨trivial, order5_free k⟩⟩
  | some b => exact ⟨_, fun k h => order5_cap b k h⟩

theorem exact5 (k : Nat) (cap : Option Nat) (h : Feasible5 k cap) :
    IsMinimum 5 k cap (cost5 k cap) := by
  obtain ⟨s, hs⟩ := order5 cap
  refine ⟨⟨_, (hs k h).1, (hs k h).2, total_installed _ _⟩, fun w hw ht => ?_⟩
  have l := low5 ht
  cases cap with
  | none => unfold cost5; simp only; omega
  | some b =>
    have := ovl5 ht hw
    unfold cost5; simp only; omega

theorem feasible5 (k : Nat) (cap : Option Nat) :
    (∃ w : Load 5, Within cap w ∧ Tolerates k w) ↔ Feasible5 k cap := by
  refine ⟨fun ⟨w, hw, ht⟩ => ?_, fun h => ?_⟩
  · cases cap with
    | none => trivial
    | some b => exact cap5 ht hw
  · obtain ⟨w, a, b, _⟩ := (exact5 k cap h).1
    exact ⟨w, a, b⟩

/-! ### Side 6 -/

/-- the minimum on side 6 for k failures -/
def cost6 (k : Nat) : Option Nat → Nat
  | none => (8*(k+1)+4)/5
  | some b => max ((8*(k+1)+4)/5) (2*(k+1) - 4*b)

/-- the numbers of failures that can be tolerated at all on side 6 -/
def Feasible6 (k : Nat) : Option Nat → Prop
  | none => True
  | some b => k + 1 ≤ 16*b

def sites6 : Nat → Site 6 := siteAt 6 (by decide) list6

theorem miles6 : ∀ t, t < 17 → t ≤ miles 16 list6 (max ((8*t+4)/5) (2*t-4)) := by
  decide +kernel
theorem once6 : ∀ i, i < 6 → ∀ j, j < 6 → ∀ h : i < 6 ∧ j < 6,
    installed sites6 (16+12) (⟨i, h.1⟩, ⟨j, h.2⟩) ≤ 1 := by decide +kernel

theorem layer6 {F : Nat → Nat → Prop} (hF : Fort 6 F) (t : Nat) (ht : t ≤ 16) :
    t ≤ su (max ((8*t+4)/5) (2*t-4))
      fun i => on (Band 6 F ((sites6 i).1.val+1) ((sites6 i).2.val+1)) 1 := by
  have h := verify_sound board6 hF list6 good6 0 0 (fun _ _ _ => Nat.zero_testBit _) verify6
    (max ((8*t+4)/5) (2*t-4))
  have h2 := miles6 t (by omega)
  have l : list6.length = 28 := by decide
  rw [hits_su (by decide) _ _ (fun e he => (good6 e he).2) _ (by rw [l]; omega)] at h
  exact Nat.le_trans h2 (by rw [Nat.zero_add] at h; exact h)

theorem order6_cap (b k : Nat) (h : k + 1 ≤ 16*b) :
    Within (some b) (installed (layered sites6 16 12 b) (cost6 k (some b))) ∧
    Tolerates k (installed (layered sites6 16 12 b) (cost6 k (some b))) := by
  constructor
  · intro x
    refine layered_cap sites6 16 12 b (fun x => once6 _ x.1.isLt _ x.2.isLt ⟨x.1.isLt, x.2.isLt⟩) _ ?_ x
    unfold cost6; simp only; omega
  · rw [tolerates_iff]
    intro F hF
    rw [mass_installed]
    let g : Site 6 → Nat := fun x => on (Band 6 F (x.1.val+1) (x.2.val+1)) 1
    have hA : 10 ≤ su 16 fun i => g (sites6 i) := layer6 hF 10 (by decide)
    have hD : 16 ≤ su (16+12) fun i => g (sites6 i) := layer6 hF 16 (by decide)
    obtain ⟨h1, h2⟩ := layered_hits sites6 16 12 b 10 16 g hA hD
    show _ ≤ su _ fun i => g (layered sites6 16 12 b i)
    unfold cost6; simp only
    by_cases c : k + 1 ≤ 10*b
    · have e : max ((8*(k+1)+4)/5) (2*(k+1) - 4*b) =
          (k+1)/10*16 + max ((8*((k+1)%10)+4)/5) (2*((k+1)%10)-4) := by omega
      have := h1 ((k+1)/10) _ ((k+1)%10) (by omega) (by rw [← e]; omega) (layer6 hF _ (by omega))
      rw [e]; omega
    · obtain ⟨u, s, e1, s1, s2⟩ : ∃ u s, k + 1 = 10*b + (6*u + s) ∧ 1 ≤ s ∧ s ≤ 6 :=
        ⟨(k - 10*b)/6, (k - 10*b)%6 + 1, by omega, by omega, by omega⟩
      have e : max ((8*(k+1)+4)/5) (2*(k+1) - 4*b) = b*16 + (u*12 + 2*s) := by omega
      have e2 : max ((8*(10+s)+4)/5) (2*(10+s)-4) = 16 + 2*s := by omega
      have l := layer6 hF (10+s) (by omega)
      rw [e2] at l
      have := h2 u (2*s) (10+s) (by omega) (by omega) l
      rw [e]; omega

theorem order6_free (k : Nat) :
    Tolerates k (installed (fun i => sites6 (i % 16)) (cost6 k none)) := by
  rw [tolerates_iff]
  intro F hF
  rw [mass_installed]
  let g : Nat → Nat := fun i => on (Band 6 F ((sites6 i).1.val+1) ((sites6 i).2.val+1)) 1
  have hA : 10 ≤ su 16 g := layer6 hF 10 (by decide)
  have hr := layer6 hF ((k+1)%10) (by omega)
  have e : cost6 k none =
      (k+1)/10*16 + max ((8*((k+1)%10)+4)/5) (2*((k+1)%10)-4) := by
    show (8*(k+1)+4)/5 = _
    omega
  show _ ≤ su _ fun i => g (i % 16)
  rw [e, su_period 16 g _ _ (by omega)]
  have := Nat.mul_le_mul_left ((k+1)/10) hA
  show _ ≤ _ + su _ g
  have hr : _ ≤ su _ g := hr
  omega

/-- one installation order is optimal for all k at once -/
theorem order6 (cap : Option Nat) : ∃ s : Nat → Site 6, ∀ k, Feasible6 k cap →
    Within cap (installed s (cost6 k cap)) ∧ Tolerates k (installed s (cost6 k cap)) := by
  cases cap with
  | none => exact ⟨_, fun k _ => ⟨trivial, order6_free k⟩⟩
  | some b => exact ⟨_, fun k h => order6_cap b k h⟩

theorem exact6 (k : Nat) (cap : Option Nat) (h : Feasible6 k cap) :
    IsMinimum 6 k cap (cost6 k cap) := by
  obtain ⟨s, hs⟩ := order6 cap
  refine ⟨⟨_, (hs k h).1, (hs k h).2, total_installed _ _⟩, fun w hw ht => ?_⟩
  have l := low6 ht
  cases cap with
  | none => unfold cost6; simp only; omega
  | some b =>
    have := ovl6 ht hw
    unfold cost6; simp only; omega

theorem feasible6 (k : Nat) (cap : Option Nat) :
    (∃ w : Load 6, Within cap w ∧ Tolerates k w) ↔ Feasible6 k cap := by
  refine ⟨fun ⟨w, hw, ht⟩ => ?_, fun h => ?_⟩
  · cases cap with
    | none => trivial
    | some b => exact cap6 ht hw
  · obtain ⟨w, a, b, _⟩ := (exact6 k cap h).1
    exact ⟨w, a, b⟩

end Pmu
