/- Distinct sites: one layer from slabs, its cost, and stacked layers (Section 10). -/
import Pmu.Slab
import Pmu.Free
namespace Pmu

variable {n : Nat} {F : Nat → Nat → Prop}

/-- cut P rows into slabs of length between 40 and 2H -/
theorem slabs {P H : Nat} (hP : 40 ≤ P) (hH : 40 ≤ H) : ∃ (m : Nat) (bd : Nat → Nat),
    bd 0 = 0 ∧ bd m = P ∧ (∀ k, k ≤ m → bd k ≤ P) ∧ m*H ≤ P + H ∧
    ∀ k, k < m → ∃ L, bd (k+1) = bd k + L ∧ 40 ≤ L ∧ L ≤ 2*H := by
  have dm : P/H*H + P%H = P := by rw [Nat.mul_comm]; exact Nat.div_add_mod P H
  have ml : P%H < H := Nat.mod_lt _ (by omega)
  by_cases c : P/H = 0
  · rw [c, Nat.zero_mul] at dm
    refine ⟨1, fun k => if k = 0 then 0 else P, rfl, rfl, fun k _ => ?_, by omega, fun k hk => ?_⟩
    · show (if k = 0 then 0 else P) ≤ P
      split <;> omega
    · have : k = 0 := by omega
      subst this
      exact ⟨P, by simp, by omega, by omega⟩
  · refine ⟨P/H, fun k => if k < P/H then k*H else P, ?_, ?_, fun k _ => ?_, by omega, fun k hk => ?_⟩
    · show (if 0 < P/H then 0*H else P) = 0
      rw [if_pos (Nat.pos_of_ne_zero c), Nat.zero_mul]
    · exact if_neg (Nat.lt_irrefl _)
    · show (if k < P/H then k*H else P) ≤ P
      split
      · have := Nat.mul_le_mul_right H (show k ≤ P/H by omega); omega
      · exact Nat.le_refl _
    · show ∃ L, (if k+1 < P/H then (k+1)*H else P) = (if k < P/H then k*H else P) + L ∧ _
      rw [if_pos hk]
      by_cases d : k+1 < P/H
      · rw [if_pos d, Nat.succ_mul]; exact ⟨H, rfl, by omega, by omega⟩
      · rw [if_neg d]
        have : P/H = k+1 := by omega
        rw [this, Nat.succ_mul] at dm
        exact ⟨H + P%H, by omega, by omega, by omega⟩

theorem hit_le_rc {Q : Nat → Nat → Prop} (i : Nat) (h : ∀ j, Band n F i j → Q i j) :
    rc n F i ≤ hit n F Q i := sm_le fun j _ _ => on_mono (fun b => ⟨h j b, b⟩) 1
theorem hit_mono {Q R : Nat → Nat → Prop} (i : Nat) (h : ∀ j, Q i j → R i j) :
    hit n F Q i ≤ hit n F R i := sm_le fun j _ _ => on_mono (fun b => ⟨h j b.1, b.2⟩) 1

/-- the slabs together sense at least 3P-2 sites of every band -/
theorem Fort.layer (h : Fort n F) (hn : 2 ≤ n) {P H m : Nat} {bd : Nat → Nat} (hP : P ≤ n)
    (hH : 24*H ≤ n) (b0 : bd 0 = 0) (bm : bd m = P) (bP : ∀ k, k ≤ m → bd k ≤ P)
    (bs : ∀ k, k < m → ∃ L, bd (k+1) = bd k + L ∧ 40 ≤ L ∧ L ≤ 2*H) :
    3*P ≤ sm P (hit n F fun i j => ∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j) + 2 := by
  let Ω : Nat → Nat → Prop := fun i j => ∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j
  -- rows z+1..x are completely sensed: they give 3(x-z)-2
  have run : ∀ z x, z ≤ x → x ≤ n → (∀ i j, z < i → i ≤ x → Band n F i j → Ω i j) →
      3*z ≤ sm z (hit n F Ω) → 3*x ≤ sm x (hit n F Ω) + 2 := by
    intro z x zx xn all g
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le zx
    have r := h.raw hn z d xn
    have : sm d (fun i => rc n F (z+i)) ≤ sm d fun i => hit n F Ω (z+i) :=
      sm_le fun i i1 i2 => hit_le_rc _ fun j b => all _ _ (by omega) (by omega) b
    rw [sm_split]; omega
  have inv : ∀ K, K ≤ m → ∃ z, z ≤ bd K ∧ 3*z ≤ sm z (hit n F Ω) ∧
      ∀ i j, z < i → i ≤ bd K → Band n F i j → Ω i j := by
    intro K
    induction K with
    | zero => intro _; exact ⟨0, Nat.zero_le _, Nat.zero_le _, fun i j a b => by omega⟩
    | succ K ih =>
      intro hK
      obtain ⟨z, z1, z2, z3⟩ := ih (by omega)
      obtain ⟨L, e, L1, L2⟩ := bs K (by omega)
      have l := bP (K+1) hK
      have sl : ∀ i j, Sens n (bd K) L i j → Ω i j := fun i j s =>
        ⟨K, by omega, by rw [e, Nat.add_sub_cancel_left]; exact s⟩
      rcases h.slab (a := bd K) (L := L) L1 (by omega) (by omega) with s | s
      · refine ⟨z, by omega, z2, fun i j i1 i2 b => ?_⟩
        by_cases c : i ≤ bd K
        · exact z3 i j i1 c b
        · exact sl i j (s i j (by omega) (by omega) b)
      · refine ⟨bd (K+1), Nat.le_refl _, ?_, fun i j a b => by omega⟩
        have r := run z (bd K) z1 (by omega) z3 z2
        have : sm L (fun i => hit n F (Sens n (bd K) L) (bd K+i)) ≤
            sm L fun i => hit n F Ω (bd K+i) :=
          sm_le fun i _ _ => hit_mono _ fun j => sl _ j
        rw [e, sm_split]; omega
  obtain ⟨z, z1, z2, z3⟩ := inv m (Nat.le_refl _)
  rw [bm] at z1 z3
  exact run z P z1 hP z3 z2

/-- cost of one slab -/
theorem slab_cost {a L : Nat} (hL : 40 ≤ L) :
    2 * tot n (fun i j => on (Sens n a L i j) 1) ≤ L*n + 5*n + 144*(L*L) := by
  have : tot n (fun i j => on (Sens n a L i j) 1) ≤ sm n (fun i =>
      on (first a + 1 ≤ i ∧ i < first a + 1 + height L) n + on (a + 1 ≤ i ∧ i < a + 1 + L) (72*L)) := by
    refine sm_le fun i _ _ => ?_
    show sm n (fun j => on (Sens n a L i j) 1) ≤ _
    by_cases r : a < i ∧ i ≤ a + L
    · rw [on_pos (P := a + 1 ≤ i ∧ i < a + 1 + L) (by omega)]
      by_cases f : Full a L i
      · rw [on_pos (P := first a + 1 ≤ i ∧ i < first a + 1 + height L) (by unfold Full at f; omega)]
        have : sm n (fun j => on (Sens n a L i j) 1) ≤ n * 1 := by
          rw [← sm_const]; exact sm_le fun j _ _ => on_le _ 1
        omega
      · have : sm n (fun j => on (Sens n a L i j) 1) ≤ sm n (fun j =>
            (on (0 ≤ j ∧ j < 0 + (8*L+2)) 1 + on (n - 8*L ≤ j ∧ j < n - 8*L + (8*L+1)) 1) +
            (on (a+1-(2+8*L) ≤ j ∧ j < a+1-(2+8*L) + (17*L+4)) 1 +
             on (n+1-(2+8*L+(a+L)) ≤ j ∧ j < n+1-(2+8*L+(a+L)) + (17*L+4)) 1)) := by
          refine sm_le fun j j1 j2 => ?_
          by_cases s : Sens n a L i j
          · rw [on_pos s]
            have p := s.2.resolve_left f
            unfold Patch at p
            by_cases c1 : 0 ≤ j ∧ j < 0 + (8*L+2)
            · rw [on_pos c1]; omega
            by_cases c2 : n - 8*L ≤ j ∧ j < n - 8*L + (8*L+1)
            · rw [on_pos c2]; omega
            by_cases c3 : a+1-(2+8*L) ≤ j ∧ j < a+1-(2+8*L) + (17*L+4)
            · rw [on_pos c3]; omega
            · rw [on_pos (P := n+1-(2+8*L+(a+L)) ≤ j ∧ j < n+1-(2+8*L+(a+L)) + (17*L+4)) (by omega)]
              omega
          · rw [on_neg s]; exact Nat.zero_le _
        rw [sm_add, sm_add, sm_add] at this
        have := sm_interval n 0 (8*L+2) 1
        have := sm_interval n (n-8*L) (8*L+1) 1
        have := sm_interval n (a+1-(2+8*L)) (17*L+4) 1
        have := sm_interval n (n+1-(2+8*L+(a+L))) (17*L+4) 1
        omega
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      exact Eq.trans (sm_congr (g := fun _ => 0) fun j _ _ => on_neg (fun s => r s.1) 1) (sm_zero n)
  rw [sm_add] at this
  have h1 := sm_interval n (first a + 1) (height L) n
  have h2 := sm_interval n (a+1) L (72*L)
  have h3 : 2 * (height L * n) ≤ L*n + 5*n := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold height; omega)
  have h4 : L*(72*L) = 72*(L*L) := by ac_rfl
  omega

theorem layer_cost {P H m : Nat} {bd : Nat → Nat} (bm : bd m = P)
    (bs : ∀ k, k < m → ∃ L, bd (k+1) = bd k + L ∧ 40 ≤ L ∧ L ≤ 2*H) :
    2 * tot n (fun i j => on (∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j) 1) ≤
      P*(n + 288*H) + m*(5*n) := by
  have h1 : tot n (fun i j => on (∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j) 1) ≤
      sm m fun k => tot n fun i j => on (Sens n (bd (k-1)) (bd (k-1+1) - bd (k-1)) i j) 1 := by
    rw [tot_swap]
    refine tot_le fun i j _ _ _ _ => ?_
    by_cases e : ∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j
    · rw [on_pos e]
      obtain ⟨k, k1, s⟩ := e
      have := sm_one (n := m) (fun k => on (Sens n (bd (k-1)) (bd (k-1+1) - bd (k-1)) i j) 1)
        (a := k+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [on_pos s] at this
      exact this
    · rw [on_neg e]; exact Nat.zero_le _
  have h2 : ∀ K, K ≤ m → 2 * (sm K fun k => tot n fun i j =>
      on (Sens n (bd (k-1)) (bd (k-1+1) - bd (k-1)) i j) 1) ≤ bd K*(n + 288*H) + K*(5*n) := by
    intro K
    induction K with
    | zero => intro _; simp [sm]
    | succ K ih =>
      intro hK
      have ih := ih (by omega)
      obtain ⟨L, e, L1, L2⟩ := bs K (by omega)
      have c := slab_cost (n := n) (a := bd K) L1
      simp only [sm, Nat.add_sub_cancel]
      rw [e, Nat.add_sub_cancel_left, Nat.add_mul, Nat.succ_mul K, Nat.mul_add L]
      have : 144*(L*L) ≤ L*(288*H) := by
        have a := Nat.mul_le_mul_left (144*L) L2
        have e1 : 144*L*(2*H) = L*(288*H) := by
          rw [show 288 = 144*2 from rfl]; ac_rfl
        have e2 : 144*L*L = 144*(L*L) := Nat.mul_assoc _ _ _
        omega
      omega
  have := h2 m (Nat.le_refl _)
  rw [bm] at this
  omega

theorem mass_on (Q B : Nat → Nat → Prop) :
    mass n (fun i j => on (Q i j) 1) B = sm n fun i => sm n fun j => on (Q i j ∧ B i j) 1 :=
  tot_congr fun i j _ _ _ _ => by
    by_cases b : B i j
    · rw [on_pos b]; exact on_congr ⟨fun q => ⟨q, b⟩, fun q => q.1⟩ 1
    · rw [on_neg b, on_neg fun q => b q.2]

/-- one layer of distinct sites for a demand t ≤ 3n-2 -/
theorem one_layer (hn : 2 ≤ n) {H t : Nat} (h1 : H*H ≤ n) (h2 : n < (H+1)*(H+1))
    (t2 : t ≤ 3*n-2) : ∃ Q : Nat → Nat → Prop,
    (∀ F, Fort n F → t ≤ mass n (fun i j => on (Q i j) 1) (Band n F)) ∧
    6 * tot n (fun i j => on (Q i j) 1) ≤ n*t + 240*n + 360*(t*H) := by
  have ⟨P, P1, P2, P3⟩ : ∃ P, t + 2 ≤ 3*P ∧ 3*P ≤ t + 4 ∧ P ≤ n :=
    ⟨(t+4)/3, by omega, by omega, by omega⟩
  have hn2 : n ≤ H*H + 2*H := by
    have : (H+1)*(H+1) = H*H + 2*H + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  have c3 : 3*(P*n) ≤ n*t + 4*n := by
    have := Nat.mul_le_mul_right n P2
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_comm t] at this; exact this
  by_cases c : 40 ≤ P ∧ 40 ≤ H
  · obtain ⟨m, bd, b0, bm, bP, mH, bs⟩ := slabs c.1 c.2
    have h40 := Nat.mul_le_mul_right H c.2
    refine ⟨fun i j => ∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j, fun F hF => ?_, ?_⟩
    · have := hF.layer hn P3 (H := H) (by omega) b0 bm bP bs
      rw [mass_on]
      have s := sm_sub 0 P (L := n)
        (hit n F fun i j => ∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j)
        (by rw [Nat.zero_add]; exact P3)
      simp only [Nat.zero_add] at s
      refine Nat.le_trans ?_ s
      have s : 3*P ≤ sm P (fun i =>
        hit n F (fun i j => ∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j) i) + 2 := this
      omega
    · have k := layer_cost (n := n) (H := H) bm bs
      show 6 * tot n (fun i j => on (∃ k, k < m ∧ Sens n (bd k) (bd (k+1) - bd k) i j) 1) ≤ _
      -- 5nm ≤ 6HP + 6n
      have a1 : m*(5*n) ≤ 5*((H+2)*(P+H)) := by
        have x := Nat.mul_le_mul_left (5*m) hn2
        have y := Nat.mul_le_mul_left (5*(H+2)) mH
        have e1 : 5*m*(H*H+2*H) = 5*(H+2)*(m*H) := by
          rw [← Nat.add_mul]; ac_rfl
        have e2 : m*(5*n) = 5*m*n := by ac_rfl
        have e3 : 5*(H+2)*(P+H) = 5*((H+2)*(P+H)) := Nat.mul_assoc _ _ _
        omega
      have a2 : (H+2)*(P+H) = P*H + H*H + 2*P + 2*H := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm H P]; omega
      have a3 : 40*P ≤ P*H := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ c.2
      have a4 : P*(n+288*H) = P*n + 288*(P*H) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      have a5 : 3*(P*H) ≤ t*H + 4*H := by
        have := Nat.mul_le_mul_right H P2
        rw [Nat.mul_assoc, Nat.add_mul] at this; exact this
      omega
  · refine ⟨fun i _ => i ≤ P, fun F hF => ?_, ?_⟩
    · have := hF.raw hn 0 P (by omega)
      simp only [Nat.zero_add] at this
      rw [mass_on]
      have e : (sm n fun i => sm n fun j => on (i ≤ P ∧ Band n F i j) 1) = sm P fun i => rc n F i := by
        rw [← sm_prefix P3]
        refine sm_congr fun i _ _ => ?_
        by_cases a : i ≤ P
        · rw [on_pos a]; exact sm_congr fun j _ _ => on_congr ⟨fun q => q.2, fun q => ⟨a, q⟩⟩ 1
        · rw [on_neg a]
          exact Eq.trans (sm_congr (g := fun _ => 0) fun j _ _ => on_neg (fun s => a s.1) 1) (sm_zero n)
      rw [e]; omega
    · show 6 * tot n (fun i _ => on (i ≤ P) 1) ≤ _
      have e : tot n (fun i _ => on (i ≤ P) 1) ≤ P*n := by
        have : tot n (fun i _ => on (i ≤ P) 1) = sm n fun i => on (i ≤ P) n :=
          sm_congr fun i _ _ => by
            rw [sm_const]
            by_cases a : i ≤ P
            · rw [on_pos a, on_pos a, Nat.mul_one]
            · rw [on_neg a, on_neg a, Nat.mul_zero]
        rw [this, sm_prefix P3 fun _ => n, sm_const]
        exact Nat.le_refl _
      by_cases p : P < 40
      · have := Nat.mul_le_mul_right n (show P ≤ 39 by omega)
        omega
      · have a : n ≤ 41*H := by
          have := Nat.mul_le_mul_right H (show H ≤ 39 by omega)
          omega
        have := Nat.mul_le_mul_right t a
        rw [Nat.mul_assoc, Nat.mul_comm H t] at this
        omega

/-- at most b devices per site, any feasible demand -/
theorem bounded_upper (hn : 2 ≤ n) {H t b : Nat} (h1 : H*H ≤ n) (h2 : n < (H+1)*(H+1))
    (t2 : t ≤ (3*n-2)*b) : ∃ w : Nat → Nat → Nat, (∀ i j, w i j ≤ b) ∧
    (∀ F, Fort n F → t ≤ mass n w (Band n F)) ∧
    6 * tot n w ≤ n*t + 240*n + 480*(t*H) := by
  have h3 : 1 ≤ H := by
    refine Nat.pos_of_ne_zero fun e => ?_
    subst e; omega
  have ⟨q, r, e, hr⟩ : ∃ q r, t = (3*n-2)*q + r ∧ r < 3*n-2 :=
    ⟨t/(3*n-2), t%(3*n-2), (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
  obtain ⟨Q, q1, q2⟩ := one_layer hn h1 h2 (t := 3*n-2) (Nat.le_refl _)
  have c1 : 6*(q * tot n (fun i j => on (Q i j) 1)) ≤
      n*((3*n-2)*q) + 240*(n*q) + 360*((3*n-2)*q*H) := by
    have := Nat.mul_le_mul_left q q2
    rw [Nat.mul_add, Nat.mul_add] at this
    have e1 : q*(6*tot n (fun i j => on (Q i j) 1)) = 6*(q * tot n (fun i j => on (Q i j) 1)) := by
      ac_rfl
    have e2 : q*(n*(3*n-2)) = n*((3*n-2)*q) := by ac_rfl
    have e3 : q*(240*n) = 240*(n*q) := by ac_rfl
    have e4 : q*(360*((3*n-2)*H)) = 360*((3*n-2)*q*H) := by ac_rfl
    omega
  have c2 : 2*(n*q) ≤ (3*n-2)*q := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have c3 : (3*n-2)*q ≤ (3*n-2)*q*H := Nat.le_mul_of_pos_right _ h3
  have c4 : n*t = n*((3*n-2)*q) + n*r := by rw [e, Nat.mul_add]
  have c5 : t*H = (3*n-2)*q*H + r*H := by rw [e, Nat.add_mul]
  by_cases r0 : r = 0
  · subst r0
    refine ⟨fun i j => q * on (Q i j) 1, fun i j => ?_, fun F hF => ?_, ?_⟩
    · have qb : q ≤ b := Nat.le_of_mul_le_mul_left
        (show (3*n-2)*q ≤ (3*n-2)*b by omega) (by omega)
      have := Nat.mul_le_mul_left q (on_le (Q i j) 1)
      show q * on (Q i j) 1 ≤ b
      omega
    · rw [mass_mul, e, Nat.add_zero, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (q1 F hF)
    · rw [tot_mul]; omega
  · obtain ⟨R, r1, r2⟩ := one_layer hn h1 h2 (t := r) (by omega)
    refine ⟨fun i j => q * on (Q i j) 1 + on (R i j) 1, fun i j => ?_, fun F hF => ?_, ?_⟩
    · have qb : q < b := Nat.lt_of_mul_lt_mul_left (show (3*n-2)*q < (3*n-2)*b by omega)
      have := Nat.mul_le_mul_left q (on_le (Q i j) 1)
      have := on_le (R i j) 1
      show q * on (Q i j) 1 + on (R i j) 1 ≤ b
      omega
    · rw [mass_add, mass_mul, e]
      have := Nat.mul_le_mul_left q (q1 F hF)
      rw [Nat.mul_comm q (3*n-2)] at this
      have := r1 F hF
      omega
    · rw [tot_add, tot_mul]; omega

/-- integer square root -/
theorem root (n : Nat) : ∃ H, H*H ≤ n ∧ n < (H+1)*(H+1) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨H, a, b⟩ := ih
    by_cases c : n + 1 < (H+1)*(H+1)
    · exact ⟨H, by omega, c⟩
    · refine ⟨H+1, by omega, ?_⟩
      have : (H+1+1)*(H+1+1) = (H+1)*(H+1) + 2*(H+1) + 1 := by
        rw [Nat.add_mul (H+1) 1, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega

end Pmu
