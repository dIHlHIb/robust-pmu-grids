/- Weighted band rows: six units per row (Sections 6, 7 and 8 of the paper). -/
import Pmu.Rows
namespace Pmu

variable {n : Nat} {F : Nat → Nat → Prop}

/-- side columns, columns within two of a diagonal, first two and last two rows -/
def Marked (n i j : Nat) : Prop :=
  i ≤ 2 ∨ n ≤ i + 1 ∨ j = 1 ∨ j = n ∨ (j ≤ i + 2 ∧ i ≤ j + 2) ∨ (n ≤ i + j + 1 ∧ i + j ≤ n + 3)

/-- ten on marked sites, one elsewhere -/
noncomputable def wt (n i j : Nat) : Nat := 1 + on (Marked n i j) 9

noncomputable def W (n : Nat) (F : Nat → Nat → Prop) (i : Nat) : Nat :=
  sm n fun j => on (Band n F i j) (wt n i j)

/-- the part of W in columns lo..hi -/
noncomputable def seg (n : Nat) (F : Nat → Nat → Prop) (i lo hi : Nat) : Nat :=
  sm n fun j => on (lo ≤ j ∧ j ≤ hi ∧ Band n F i j) (wt n i j)

theorem seg_le (i lo hi : Nat) : seg n F i lo hi ≤ W n F i :=
  sm_le fun _ _ _ => on_mono (fun h => h.2.2) _

theorem seg_add {i lo hi lo' hi' : Nat} (h : hi < lo') :
    seg n F i lo hi + seg n F i lo' hi' ≤ W n F i := by
  unfold seg W
  rw [← sm_add]
  refine sm_le fun j _ _ => ?_
  by_cases a : lo ≤ j ∧ j ≤ hi ∧ Band n F i j
  · rw [on_pos a, on_pos a.2.2, on_neg (by omega)]; exact Nat.le_refl _
  · rw [on_neg a, Nat.zero_add]; exact on_mono (fun h => h.2.2) _

theorem seg_ge {i lo hi : Nat} (l : List Nat) (nd : l.Nodup)
    (h : ∀ x ∈ l, lo ≤ x ∧ x ≤ hi ∧ Band n F i x) : l.length ≤ seg n F i lo hi := by
  refine Nat.le_trans ?_ (sm_list (fun j => on (lo ≤ j ∧ j ≤ hi ∧ Band n F i j) (wt n i j)) l nd
    fun x hx => (h x hx).2.2.1.2.2)
  clear nd
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [on_pos (h a List.mem_cons_self)]
    have u : 1 ≤ wt n i a := by unfold wt; omega
    omega

theorem seg_mark {i lo hi x : Nat} (a : lo ≤ x) (b : x ≤ hi) (h : Band n F i x)
    (m : Marked n i x) : 10 ≤ seg n F i lo hi := by
  have := sm_one (n := n) (fun j => on (lo ≤ j ∧ j ≤ hi ∧ Band n F i j) (wt n i j))
    h.1.2.2.1 h.1.2.2.2
  simp only [on_pos (show lo ≤ x ∧ x ≤ hi ∧ Band n F i x from ⟨a, b, h⟩)] at this
  unfold wt at this
  rw [on_pos m] at this
  exact this

theorem Fort.seg3 (h : Fort n F) {i a lo hi : Nat} (f : F i a) (l1 : lo ≤ a - 1)
    (l2 : a + 1 ≤ hi) : 3 ≤ seg n F i lo hi := by
  have b := h.inside f
  by_cases c : a = 1 ∨ a = n
  · have := seg_mark (n := n) (lo := lo) (hi := hi) (by omega) (by omega) (h.bSelf f)
      (by unfold Marked; omega)
    omega
  · exact seg_ge [a-1, a, a+1] (by simp; omega) (by
      simpa using ⟨⟨l1, by omega, h.bLeft f (by omega)⟩, ⟨by omega, by omega, h.bSelf f⟩,
        ⟨by omega, l2, h.bRight f (by omega)⟩⟩)

theorem Fort.seg5 (h : Fort n F) {i a c lo hi : Nat} (f : F i a) (g : F i c) (d : a + 2 ≤ c)
    (l1 : lo ≤ a - 1) (l2 : c + 1 ≤ hi) : 5 ≤ seg n F i lo hi := by
  have b := h.inside f
  have b' := h.inside g
  by_cases e : a = 1
  · have := seg_mark (n := n) (lo := lo) (hi := hi) (by omega) (by omega) (h.bSelf f)
      (by unfold Marked; omega)
    omega
  by_cases e' : c = n
  · have := seg_mark (n := n) (lo := lo) (hi := hi) (by omega) (by omega) (h.bSelf g)
      (by unfold Marked; omega)
    omega
  · exact seg_ge [a-1, a, a+1, c, c+1] (by simp; omega) (by
      simpa using ⟨⟨l1, by omega, h.bLeft f (by omega)⟩, ⟨by omega, by omega, h.bSelf f⟩,
        ⟨by omega, by omega, h.bRight f (by omega)⟩, ⟨by omega, by omega, h.bSelf g⟩,
        ⟨by omega, l2, h.bRight g (by omega)⟩⟩)

theorem rc_le_W (i : Nat) : rc n F i ≤ W n F i :=
  sm_le fun _ _ _ => on_le_on fun _ => by unfold wt; omega

theorem marked_flipR {i j : Nat} (_h1 : 1 ≤ i) (h2 : i ≤ n) :
    Marked n i j ↔ Marked n (n+1-i) j := by unfold Marked; omega
theorem marked_flipC {i j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ n) :
    Marked n i j ↔ Marked n i (n+1-j) := by unfold Marked; omega

theorem W_flipR {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    W n (fun i j => F (n+1-i) j) i = W n F (n+1-i) :=
  sm_congr fun _ _ _ => by
    unfold wt; rw [on_congr (band_flipR h1 h2), on_congr (marked_flipR h1 h2)]
theorem rc_flipR {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    rc n (fun i j => F (n+1-i) j) i = rc n F (n+1-i) :=
  sm_congr fun _ _ _ => on_congr (band_flipR h1 h2) _
theorem W_flipC (i : Nat) : W n (fun i j => F i (n+1-j)) i = W n F i := by
  unfold W
  rw [← sm_reflect n fun j => on (Band n F i j) (wt n i j)]
  refine sm_congr fun j a b => ?_
  unfold wt; rw [on_congr (band_flipC a b), on_congr (marked_flipC a b)]

/-- two consecutive rows strictly between the diagonals: both extremes are in the lower row -/
theorem Fort.inner (h : Fort n F) {i j : Nat} (hj : 1 ≤ j) (hi : j ≤ i) (hn : j ≤ n)
    (r : ∀ c, F (j-1) c ∨ F j c → i < c ∧ c + i < n + 1) :
    ∃ q p, F j q ∧ F j p ∧ ∀ c, F (j-1) c → q < c ∧ c < p := by
  have e : j - 1 + 1 = j := by omega
  obtain ⟨p, a, m⟩ := h.pairMax (i := j-1) (by omega)
  obtain ⟨q, a', m'⟩ := h.pairMin (i := j-1) (by omega)
  rw [e] at a a' m m'
  have fp : F j p := by
    rcases a with ⟨f, l⟩ | ⟨f, _⟩
    · have := r p (Or.inl f); omega
    · exact f
  have fq : F j q := by
    rcases a' with ⟨f, l⟩ | ⟨f, _⟩
    · have := r q (Or.inl f); omega
    · exact f
  refine ⟨q, p, fq, fp, fun c f => ?_⟩
  have rc := r c (Or.inl f)
  constructor
  · refine Nat.lt_of_le_of_ne (m' c (Or.inl f)) fun g => ?_
    subst g
    have := h.travelL (j-1) q f fun x l => by
      rw [e]
      exact ⟨fun y => by have := m' x (Or.inl y); omega, fun y => by have := m' x (Or.inr y); omega⟩
    omega
  · refine Nat.lt_of_le_of_ne (m c (Or.inl f)) fun g => ?_
    subst g
    have := h.travel (j-1) c f fun x l => by
      rw [e]
      exact ⟨fun y => by have := m x (Or.inl y); omega, fun y => by have := m x (Or.inr y); omega⟩
    omega

theorem Fort.innerStep (h : Fort n F) {i j : Nat} (hj : 2 ≤ j) (hn : j ≤ n)
    (r : ∀ c, F (j-1) c ∨ F j c → i < c ∧ c + i < n + 1) {q p : Nat} (fq : F j q) (fp : F j p)
    (s : ∀ c, F (j-1) c → q < c ∧ c < p) :
    ∀ c, F (j-1-1) c ∨ F (j-1) c → i < c ∧ c + i < n + 1 := by
  intro c f
  rcases f with f | f
  · have x := h.incDown f (by omega)
    rw [show j-1-1+1 = j-1 by omega, show j-1-1+2 = j by omega] at x
    have := r q (Or.inr fq)
    have := r p (Or.inr fp)
    rcases x with x | x | x | x
    · have := s _ x; omega
    · have := s _ x; omega
    · have := s _ x; omega
    · exact r c (Or.inr x)
  · exact r c (Or.inl f)

theorem Fort.span_half (h : Fort n F) {i : Nat} (h1 : 3 ≤ i) (h2 : i + 2 ≤ n)
    (hh : i + i ≤ n + 1) (t : rc n F i ≤ 5) :
    ∃ q p g, Band n F i q ∧ Band n F i p ∧ q ≤ g ∧ g ≤ p ∧ (g = i ∨ g + i = n + 1) := by
  refine Classical.byContradiction fun no => ?_
  have no : ∀ q p g, Band n F i q → Band n F i p → q ≤ g → g ≤ p → (g = i ∨ g + i = n + 1) →
      False := fun q p g a b c d e => no ⟨q, p, g, a, b, c, d, e⟩
  have e : i - 1 + 1 = i := by omega
  have sub : ∀ c, F (i-1) c ∨ F i c → Band n F i c := fun c f => by
    rcases f with f | f
    · have := h.bDown f (by omega); rwa [e] at this
    · exact h.bSelf f
  obtain ⟨p, a, m⟩ := h.pairMax (i := i-1) (by omega)
  obtain ⟨q, a', m'⟩ := h.pairMin (i := i-1) (by omega)
  rw [e] at a a' m m'
  have bp : Band n F i p := sub p (by rcases a with a | a; exact Or.inl a.1; exact Or.inr a.1)
  have bq : Band n F i q := sub q (by rcases a' with a | a; exact Or.inl a.1; exact Or.inr a.1)
  have n1 := no q p i bq bp
  have n2 := no q p (n+1-i) bq bp
  have r : i < q ∧ p + i < n + 1 := by
    have a : i ≤ p := by rcases a with a | a <;> omega
    have a' : q + i ≤ n + 1 := by rcases a' with a | a <;> omega
    refine ⟨?_, ?_⟩
    · exact Nat.lt_of_not_le fun l => n1 l a (Or.inl rfl)
    · exact Nat.lt_of_not_le fun l => n2 (by omega) (by omega) (Or.inr (by omega))
  have r0 : ∀ c, F (i-1) c ∨ F i c → i < c ∧ c + i < n + 1 := fun c f => by
    have := m c f; have := m' c f; omega
  obtain ⟨q0, p0, f0, g0, s0⟩ := h.inner (by omega) (Nat.le_refl i) (by omega) r0
  have r1 := h.innerStep (by omega) (by omega) r0 f0 g0 s0
  obtain ⟨q1, p1, f1, g1, s1⟩ := h.inner (j := i-1) (by omega) (by omega) (by omega) r1
  have r2 := h.innerStep (j := i-1) (by omega) (by omega) r1 f1 g1 s1
  obtain ⟨q2, p2, f2, _, _⟩ := h.inner (j := i-1-1) (by omega) (by omega) (by omega) r2
  have x := s1 q2 f2
  have y := s0 q1 f1
  have z := s0 p1 g1
  have b1 := r0 q0 (Or.inr f0)
  have b2 := r0 p0 (Or.inr g0)
  have := rc_ge (n := n) (F := F) (i := i) [q0-1, q0, q0+1, p0-1, p0, p0+1] (by simp; omega)
    (by simpa using ⟨h.bLeft f0 (by omega), h.bSelf f0, h.bRight f0 (by omega),
      h.bLeft g0 (by omega), h.bSelf g0, h.bRight g0 (by omega)⟩)
  simp at this; omega

/-- a short interior row has a diagonal column in its span -/
theorem Fort.span (h : Fort n F) {i : Nat} (h1 : 3 ≤ i) (h2 : i + 2 ≤ n) (t : rc n F i ≤ 5) :
    ∃ q p g, Band n F i q ∧ Band n F i p ∧ q ≤ g ∧ g ≤ p ∧ (g = i ∨ g + i = n + 1) := by
  by_cases hh : i + i ≤ n + 1
  · exact h.span_half h1 h2 hh t
  · have e : n+1-(n+1-i) = i := by omega
    obtain ⟨q, p, g, a, b, c, d, f⟩ := h.flipR.span_half (i := n+1-i) (by omega) (by omega) (by omega)
      (by rw [rc_flipR (by omega) (by omega), e]; exact t)
    rw [band_flipR (by omega) (by omega), e] at a b
    exact ⟨q, p, g, a, b, c, d, by omega⟩

/-- A row of weight below six: its band sites avoid both sides and the columns within two of a
column g, and lie on both sides of g. -/
structure Split (n : Nat) (F : Nat → Nat → Prop) (i g : Nat) : Prop where
  lo : 3 ≤ i
  hi : i + 2 ≤ n
  away : ∀ c, Band n F i c → 2 ≤ c ∧ c + 1 ≤ n ∧ (c + 3 ≤ g ∨ g + 3 ≤ c)
  left : ∃ q, Band n F i q ∧ q + 3 ≤ g
  right : ∃ p, Band n F i p ∧ g + 3 ≤ p

theorem Fort.split (h : Fort n F) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) (t : W n F i < 6) :
    ∃ g, Split n F i g := by
  have un : ∀ c, Band n F i c → ¬Marked n i c := fun c b m => by
    have := seg_mark (n := n) (F := F) (Nat.zero_le _) b.1.2.2.2 b m
    have := seg_le (n := n) (F := F) i 0 n
    omega
  have := rc_le_W (n := n) (F := F) i
  have b0 : ∃ c, Band n F i c := by
    obtain ⟨c, f⟩ := h.pair (i := i-1) (by omega)
    rw [Nat.sub_add_cancel h1] at f
    rcases f with f | f
    · have := h.bDown f (by omega); rw [Nat.sub_add_cancel h1] at this; exact ⟨c, this⟩
    · exact ⟨c, h.bSelf f⟩
  obtain ⟨c, bc⟩ := b0
  have u := un c bc
  unfold Marked at u
  obtain ⟨q, p, g, bq, bp, l1, l2, hg⟩ := h.span (i := i) (by omega) (by omega) (by omega)
  have aw : ∀ c, Band n F i c → 2 ≤ c ∧ c + 1 ≤ n ∧ (c + 3 ≤ g ∨ g + 3 ≤ c) := fun c b => by
    have u := un c b
    have := b.1
    unfold Marked at u; omega
  have := aw q bq
  have := aw p bp
  exact ⟨g, by omega, by omega, aw, ⟨q, bq, by omega⟩, ⟨p, bp, by omega⟩⟩

theorem Split.flipR {i g : Nat} (s : Split n F i g) :
    Split n (fun i j => F (n+1-i) j) (n+1-i) g := by
  have := s.lo; have := s.hi
  have e : n+1-(n+1-i) = i := by omega
  have b : ∀ c, Band n (fun i j => F (n+1-i) j) (n+1-i) c ↔ Band n F i c := fun c => by
    rw [band_flipR (by omega) (by omega), e]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro c; rw [b]; exact s.away c
  · simp only [b]; exact s.left
  · simp only [b]; exact s.right

theorem Split.flipC {i g : Nat} (s : Split n F i g) (hg : g ≤ n) :
    Split n (fun i j => F i (n+1-j)) i (n+1-g) := by
  have hm : ∀ {c}, 1 ≤ c → c ≤ n → Band n F i c → Band n (fun i j => F i (n+1-j)) i (n+1-c) :=
    fun {c} a b x => by
      rw [band_flipC (by omega) (by omega), show n+1-(n+1-c) = c by omega]; exact x
  refine ⟨s.lo, s.hi, ?_, ?_, ?_⟩
  · intro c b
    have := b.1
    rw [band_flipC (by omega) (by omega)] at b
    have := s.away _ b; omega
  · obtain ⟨p, b, l⟩ := s.right
    have := b.1
    exact ⟨n+1-p, hm (by omega) (by omega) b, by omega⟩
  · obtain ⟨p, b, l⟩ := s.left
    have := b.1
    exact ⟨n+1-p, hm (by omega) (by omega) b, by omega⟩

/-- the end of a group in row i+1 is forced one step further out in row i+2 -/
theorem Fort.pushL (h : Fort n F) {i m : Nat} (f : F (i+1) m) (l : 2 ≤ m) (a : ¬F (i+1) (m-1))
    (b : ¬F (i+1) (m-2)) (c : ¬F i (m-1)) : F (i+2) (m-1) := by
  have x := h.inside f
  rcases h.right (j := m-1) x.1 x.2.1 (by omega) (by omega) a
    (by rw [Nat.sub_add_cancel (by omega)]; exact f) with y | y | y
  · exact (b y).elim
  · exact (c y).elim
  · exact y
theorem Fort.pushR (h : Fort n F) {i m : Nat} (f : F (i+1) m) (l : m + 1 ≤ n) (a : ¬F (i+1) (m+1))
    (b : ¬F (i+1) (m+2)) (c : ¬F i (m+1)) : F (i+2) (m+1) := by
  have x := h.inside f
  rcases h.left (j := m+1) x.1 x.2.1 (by omega) l a f with y | y | y
  · exact (b y).elim
  · exact (c y).elim
  · exact y

/-- the group of row i+1 right of g, if row i has no fort site there -/
theorem Fort.remote (h : Fort n F) {i g : Nat} (s : Split n F i g)
    (e : ∀ c, F i c → c + 3 ≤ g) (ne : ∃ p, F (i+1) p ∧ g + 3 ≤ p) :
    5 ≤ seg n F (i+2) (g+1) (n+9) := by
  have h1 := s.lo
  have aw : ∀ c, F (i+1) c → 2 ≤ c ∧ c + 1 ≤ n ∧ (c + 3 ≤ g ∨ g + 3 ≤ c) :=
    fun c f => s.away c (h.bUp f (by omega))
  obtain ⟨m, ⟨fm, gm⟩, mm⟩ := exists_min ne
  obtain ⟨M, ⟨fM, gM⟩, mM⟩ := exists_max n ne fun x hx => (h.inside hx.1).2.2.2
  have := aw m fm
  have := aw M fM
  have := mm M ⟨fM, gM⟩
  have a := h.pushL fm (by omega) (fun f => by have := aw _ f; have := mm _ ⟨f, by omega⟩; omega)
    (fun f => by have := aw _ f; have := mm _ ⟨f, by omega⟩; omega) (fun f => by have := e _ f; omega)
  have b := h.pushR fM (by omega) (fun f => by have := aw _ f; have := mM _ ⟨f, by omega⟩; omega)
    (fun f => by have := aw _ f; have := mM _ ⟨f, by omega⟩; omega) (fun f => by have := e _ f; omega)
  exact h.seg5 a b (by omega) (by omega) (by omega)

/-- case "empty fort row", one direction -/
theorem Fort.empty_down (h : Fort n F) {i g : Nat} (s : Split n F i g) (e : ∀ c, ¬F i c) :
    6 ≤ W n F (i+1) ∧ 10 ≤ W n F (i+2) := by
  have h1 := s.lo
  have h2 := s.hi
  have all : ∀ c, Band n F i c → F (i+1) c := fun c b => by
    rcases b.2 with f | f | f | f | f
    · exact (e _ f).elim
    · rcases h.up b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2 (e c) f with x | x | x
      · exact x
      · exact (e _ x).elim
      · exact (e _ x).elim
    · exact f
    · exact (e _ f).elim
    · exact (e _ f).elim
  obtain ⟨q, bq, lq⟩ := s.left
  obtain ⟨p, bp, lp⟩ := s.right
  constructor
  · have a := h.seg3 (lo := 0) (hi := g) (all q bq) (by omega) (by omega)
    have b := h.seg3 (lo := g+1) (hi := n+9) (all p bp) (by omega) (by have := bp.1; omega)
    have := seg_add (n := n) (F := F) (i := i+1) (lo := 0) (lo' := g+1) (hi' := n+9) (Nat.lt_succ_self g)
    omega
  · have aw : ∀ c, F (i+1) c → 2 ≤ c ∧ c + 1 ≤ n ∧ (c + 3 ≤ g ∨ g + 3 ≤ c) :=
      fun c f => s.away c (h.bUp f (by omega))
    have b := h.remote s (fun c f => (e c f).elim) ⟨p, all p bp, lp⟩
    have ne : ∃ q, F (i+1) q ∧ q + 3 ≤ g := ⟨q, all q bq, lq⟩
    obtain ⟨m, ⟨fm, gm⟩, mm⟩ := exists_min ne
    obtain ⟨M, ⟨fM, gM⟩, mM⟩ := exists_max n ne fun x hx => (h.inside hx.1).2.2.2
    have := aw m fm
    have := aw M fM
    have := mm M ⟨fM, gM⟩
    have x := h.pushL fm (by omega) (fun f => by have := mm _ ⟨f, by omega⟩; omega)
      (fun f => by have := mm _ ⟨f, by omega⟩; omega) (e _)
    have y := h.pushR fM (by omega)
      (fun f => by have := aw _ f; have := mM (M+1); have := fun l => this ⟨f, l⟩; omega)
      (fun f => by have := aw _ f; have := mM (M+2); have := fun l => this ⟨f, l⟩; omega) (e _)
    have a := h.seg5 (lo := 0) (hi := g) x y (by omega) (by omega) (by omega)
    have := seg_add (n := n) (F := F) (i := i+2) (lo := 0) (lo' := g+1) (hi' := n+9) (Nat.lt_succ_self g)
    omega

/-- case "nonempty fort row": fort sites of row i left of g, extremes α and β -/
structure Lft (n : Nat) (F : Nat → Nat → Prop) (i g α β : Nat) : Prop extends Split n F i g where
  fα : F i α
  fβ : F i β
  mα : ∀ c, F i c → α ≤ c
  mβ : ∀ c, F i c → c ≤ β
  lβ : β + 3 ≤ g

theorem Lft.flipR {i g α β : Nat} (s : Lft n F i g α β) :
    Lft n (fun i j => F (n+1-i) j) (n+1-i) g α β := by
  have := s.lo; have := s.hi
  have e : n+1-(n+1-i) = i := by omega
  refine ⟨s.toSplit.flipR, ?_, ?_, ?_, ?_, s.lβ⟩
  · show F (n+1-(n+1-i)) α; rw [e]; exact s.fα
  · show F (n+1-(n+1-i)) β; rw [e]; exact s.fβ
  · show ∀ c, F (n+1-(n+1-i)) c → _; rw [e]; exact s.mα
  · show ∀ c, F (n+1-(n+1-i)) c → _; rw [e]; exact s.mβ

theorem Lft.down (h : Fort n F) {i g α β : Nat} (s : Lft n F i g α β) :
    (F (i+1) (α-1) → 6 ≤ W n F (i+1) ∧ 8 ≤ W n F (i+2)) ∧
    (F (i+1) (β+1) → 6 ≤ W n F (i+1) ∧ 8 ≤ W n F (i+2)) ∧
    (F (i+1) (α-1) → F (i+1) (β+1) → 8 ≤ W n F (i+1)) := by
  have h1 := s.lo
  have h2 := s.hi
  have lb := s.lβ
  have ab := s.mα β s.fβ
  have aw : ∀ c, F (i+1) c → 2 ≤ c ∧ c + 1 ≤ n ∧ (c + 3 ≤ g ∨ g + 3 ≤ c) :=
    fun c f => s.away c (h.bUp f (by omega))
  have e : ∀ c, F i c → c + 3 ≤ g := fun c f => by have := s.mβ c f; omega
  obtain ⟨p, bp, lp⟩ := s.right
  have np : ¬F i p := fun f => by have := e _ f; omega
  have fp : F (i+1) p := by
    rcases bp.2 with f | f | f | f | f
    · exact (np f).elim
    · rcases h.up bp.1.1 bp.1.2.1 bp.1.2.2.1 bp.1.2.2.2 np f with x | x | x
      · exact x
      · have := e _ x; omega
      · have := e _ x; omega
    · exact f
    · have := e _ f; omega
    · have := e _ f; omega
  have r3 := h.seg3 (lo := g+1) (hi := n+9) fp (by omega) (by have := bp.1; omega)
  have r5 := h.remote s.toSplit e ⟨p, fp, lp⟩
  have a1 := seg_add (n := n) (F := F) (i := i+1) (lo := 0) (lo' := g+1) (hi' := n+9) (Nat.lt_succ_self g)
  have a2 := seg_add (n := n) (F := F) (i := i+2) (lo := 0) (lo' := g+1) (hi' := n+9) (Nat.lt_succ_self g)
  refine ⟨fun f => ?_, fun f => ?_, fun f f' => ?_⟩
  · have := h.seg3 (lo := 0) (hi := g) f (by omega) (by omega)
    obtain ⟨m, fm, mm⟩ := exists_min ⟨_, f⟩
    have := aw m fm
    have l := mm _ f
    have := aw _ f
    have x := h.pushL fm (by omega) (fun f => by have := mm _ f; omega)
      (fun f => by have := mm _ f; omega) (fun f => by have := s.mα _ f; omega)
    have := h.seg3 (lo := 0) (hi := g) x (by omega) (by omega)
    omega
  · have := h.seg3 (lo := 0) (hi := g) f (by omega) (by omega)
    obtain ⟨M, ⟨fM, gM⟩, mM⟩ := exists_max (P := fun c => F (i+1) c ∧ c + 3 ≤ g) n
      ⟨β+1, f, by have := aw _ f; omega⟩ fun x hx => (h.inside hx.1).2.2.2
    have := aw M fM
    have l := mM (β+1) ⟨f, by have := aw _ f; omega⟩
    have x := h.pushR fM (by omega)
      (fun f => by have := aw _ f; have := mM (M+1); have := fun l => this ⟨f, l⟩; omega)
      (fun f => by have := aw _ f; have := mM (M+2); have := fun l => this ⟨f, l⟩; omega)
      (fun f => by have := s.mβ _ f; omega)
    have := h.seg3 (lo := 0) (hi := g) x (by omega) (by omega)
    omega
  · have := h.seg5 (lo := 0) (hi := g) f f' (by have := aw _ f; omega) (by omega) (by omega)
    omega

end Pmu
