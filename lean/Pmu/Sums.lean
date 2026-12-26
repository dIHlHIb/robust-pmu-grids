/- Finite sums over 1, …, n of natural numbers. -/
namespace Pmu
open Classical

/-- f 1 + … + f n -/
def sm : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sm n f + f (n+1)

/-- v if P holds, otherwise 0 -/
noncomputable def on (P : Prop) (v : Nat) : Nat := if P then v else 0

theorem on_pos {P : Prop} (h : P) (v : Nat) : on P v = v := if_pos h
theorem on_neg {P : Prop} (h : ¬P) (v : Nat) : on P v = 0 := if_neg h
theorem on_le (P : Prop) (v : Nat) : on P v ≤ v := by
  by_cases h : P
  · rw [on_pos h]; exact Nat.le_refl _
  · rw [on_neg h]; exact Nat.zero_le _
theorem on_mono {P Q : Prop} (h : P → Q) (v : Nat) : on P v ≤ on Q v := by
  by_cases p : P
  · rw [on_pos p, on_pos (h p)]; exact Nat.le_refl _
  · rw [on_neg p]; exact Nat.zero_le _
theorem on_congr {P Q : Prop} (h : P ↔ Q) (v : Nat) : on P v = on Q v := by
  rw [propext h]
theorem on_le_on {P : Prop} {u v : Nat} (h : P → u ≤ v) : on P u ≤ on P v := by
  by_cases p : P
  · rw [on_pos p, on_pos p]; exact h p
  · rw [on_neg p]; exact Nat.zero_le _

theorem sm_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) :
    sm n f ≤ sm n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih fun i a b => h i a (by omega)
    have := h (n+1) (by omega) (by omega)
    simp only [sm]; omega

theorem sm_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    sm n f = sm n g :=
  Nat.le_antisymm (sm_le fun i a b => Nat.le_of_eq (h i a b))
    (sm_le fun i a b => Nat.le_of_eq (h i a b).symm)

theorem sm_add (n : Nat) (f g : Nat → Nat) : sm n (fun i => f i + g i) = sm n f + sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm]; omega

theorem sm_const (n c : Nat) : sm n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp only [sm, ih, Nat.succ_mul]

theorem sm_zero (n : Nat) : sm n (fun _ => 0) = 0 := by rw [sm_const]; rfl

theorem sm_mul (n c : Nat) (f : Nat → Nat) : sm n (fun i => c * f i) = c * sm n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm, ih, Nat.mul_add]

theorem sm_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sm n (fun i => sm m fun j => f i j) = sm m (fun j => sm n fun i => f i j) := by
  induction n with
  | zero => simp only [sm]; rw [sm_zero]
  | succ n ih => simp only [sm]; rw [ih, sm_add]

/-- cut a sum in two -/
theorem sm_split (a b : Nat) (f : Nat → Nat) :
    sm (a + b) f = sm a f + sm b (fun i => f (a + i)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show sm (a + b) f + f (a + b + 1) = _ + (sm b _ + f (a + (b + 1)))
    rw [ih, Nat.add_assoc a b 1]; omega

theorem sm_reflect (n : Nat) (f : Nat → Nat) : sm n (fun i => f (n + 1 - i)) = sm n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h := sm_split 1 n f
    rw [Nat.add_comm 1 n] at h
    rw [h]
    have h2 : sm n (fun i => f (n + 1 + 1 - i)) = sm n (fun i => f (1 + i)) := by
      rw [← ih fun i => f (1 + i)]
      exact sm_congr fun i a b => by
        show f (n + 1 + 1 - i) = f (1 + (n + 1 - i))
        congr 1; omega
    show sm n (fun i => f (n + 1 + 1 - i)) + f (n + 1 + 1 - (n + 1)) = _
    rw [h2]
    have : n + 1 + 1 - (n + 1) = 1 := by omega
    rw [this]
    show _ + f 1 = (0 + f 1) + _
    omega

theorem sm_one {n : Nat} (f : Nat → Nat) {a : Nat} (h1 : 1 ≤ a) (h2 : a ≤ n) :
    f a ≤ sm n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sm]
    by_cases h : a = n + 1
    · subst h; omega
    · have := ih (by omega); omega

theorem sm_delta {n a : Nat} (h1 : 1 ≤ a) (h2 : a ≤ n) (v : Nat → Nat) :
    sm n (fun i => on (i = a) (v i)) = v a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sm]
    by_cases h : a = n + 1
    · subst h
      rw [on_pos rfl, sm_congr (g := fun _ => 0), sm_zero, Nat.zero_add]
      intro i _ _; exact on_neg (by omega) _
    · rw [ih (by omega), on_neg (by omega)]; omega

/-- distinct indices contribute separately -/
theorem sm_list {n : Nat} (f : Nat → Nat) (l : List Nat) (nd : l.Nodup)
    (hl : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) : (l.map f).sum ≤ sm n f := by
  induction l generalizing f with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [List.nodup_cons] at nd
    have e : sm n f = sm n (fun i => on (i = a) (f i)) + sm n (fun i => on (i ≠ a) (f i)) := by
      rw [← sm_add]
      refine sm_congr fun i _ _ => ?_
      by_cases h : i = a
      · rw [on_pos h, on_neg (by simpa using h)]; rfl
      · rw [on_neg h, on_pos h]; omega
    rw [e, sm_delta ha.1 ha.2 f, List.map_cons, List.sum_cons]
    have h1 := ih (fun i => on (i ≠ a) (f i)) nd.2 fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h2 : l.map (fun i => on (i ≠ a) (f i)) = l.map f :=
      List.map_congr_left fun x hx => on_pos (fun (h : x = a) => nd.1 (h ▸ hx)) _
    rw [h2] at h1
    omega

/-- sum over the square 1..n × 1..n -/
def tot (n : Nat) (w : Nat → Nat → Nat) : Nat := sm n fun i => sm n fun j => w i j

theorem tot_le {n : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → f i j ≤ g i j) : tot n f ≤ tot n g :=
  sm_le fun i a b => sm_le fun j c d => h i j a b c d
theorem tot_congr {n : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → f i j = g i j) : tot n f = tot n g :=
  sm_congr fun i a b => sm_congr fun j c d => h i j a b c d
theorem tot_add (n : Nat) (f g : Nat → Nat → Nat) :
    tot n (fun i j => f i j + g i j) = tot n f + tot n g := by
  unfold tot; rw [← sm_add]; exact sm_congr fun i _ _ => sm_add _ _ _
theorem tot_mul (n c : Nat) (f : Nat → Nat → Nat) :
    tot n (fun i j => c * f i j) = c * tot n f := by
  unfold tot; rw [← sm_mul]; exact sm_congr fun i _ _ => sm_mul _ _ _
theorem tot_zero (n : Nat) : tot n (fun _ _ => 0) = 0 := by
  unfold tot; simp only [sm_zero]
theorem tot_swap (n m : Nat) (f : Nat → Nat → Nat → Nat) :
    sm m (fun k => tot n (f k)) = tot n fun i j => sm m fun k => f k i j := by
  unfold tot; rw [sm_swap]; exact sm_congr fun i _ _ => sm_swap _ _ _

/-- the load on a region -/
noncomputable def mass (n : Nat) (w : Nat → Nat → Nat) (P : Nat → Nat → Prop) : Nat :=
  tot n fun i j => on (P i j) (w i j)

theorem mass_le_tot (n : Nat) (w : Nat → Nat → Nat) (P : Nat → Nat → Prop) :
    mass n w P ≤ tot n w := tot_le fun _ _ _ _ _ _ => on_le _ _

theorem on_add (P : Prop) (u v : Nat) : on P (u + v) = on P u + on P v := by
  by_cases h : P
  · simp only [on_pos h]
  · simp only [on_neg h]
theorem on_mul (P : Prop) (u v : Nat) : on P (u * v) = u * on P v := by
  by_cases h : P
  · simp only [on_pos h]
  · simp only [on_neg h]; rfl

theorem mass_add (n : Nat) (u v : Nat → Nat → Nat) (P : Nat → Nat → Prop) :
    mass n (fun i j => u i j + v i j) P = mass n u P + mass n v P := by
  unfold mass; rw [← tot_add]; exact tot_congr fun _ _ _ _ _ _ => on_add _ _ _
theorem mass_mul (n c : Nat) (v : Nat → Nat → Nat) (P : Nat → Nat → Prop) :
    mass n (fun i j => c * v i j) P = c * mass n v P := by
  unfold mass; rw [← tot_mul]; exact tot_congr fun _ _ _ _ _ _ => on_mul _ _ _
theorem mass_le {n : Nat} {u v : Nat → Nat → Nat} {P : Nat → Nat → Prop}
    (h : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → P i j → u i j ≤ v i j) :
    mass n u P ≤ mass n v P :=
  tot_le fun i j a b c d => on_le_on (h i j a b c d)

end Pmu
