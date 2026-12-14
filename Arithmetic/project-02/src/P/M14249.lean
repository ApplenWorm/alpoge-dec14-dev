import P.M84505
import P.M69557

noncomputable section
namespace w439130.v240138.w692647.w678541
open w563048.V
open scoped Classical Pointwise

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L] {x : v921748 K L} {u : L}
  {R : Subring K} {O : Subring L}

variable (x u) in
def D (z : L) : L := w243281 x z / u

omit [IsAlgClosed K] [w523590 K L] in
theorem w046667 (a : K) : x.ev (algebraMap K L a) = a := x.w362701 (by simp)

omit [IsAlgClosed K] [w523590 K L] in
theorem w165235 (a : K) : D x u (algebraMap K L a) = 0 := by simp [D, w243281, w046667]

omit [IsAlgClosed K] [w523590 K L] in
theorem w324890 : D x u 1 = 0 := by simpa using w165235 (x := x) (u := u) (1 : K)

theorem w717784 {y z : L} (hy : x.1 y ≤ 1) (hz : x.1 z ≤ 1) : D x u (y + z) = D x u y + D x u z := by
  simp only [D, w243281, x.w265443 hy hz, map_add]; ring

theorem w079083 {y z : L} (hy : x.1 y ≤ 1) (hz : x.1 z ≤ 1) :
    D x u (y * z) = y * D x u z + algebraMap K L (x.ev z) * D x u y := by
  simp only [D, w243281, x.w254328 hy hz, map_mul]; ring

theorem w949062 {y : L} (hy : x.1 y ≤ 1) : D x u (-y) = -D x u y := by
  have := w717784 (u := u) hy ((x.1.map_neg y).trans_le hy)
  have z := w165235 (x := x) (u := u) (0 : K)
  rw [map_zero] at z
  rw [add_neg_cancel, z] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem w049401 (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) {G : Set L} (hG : gen R G ≤ O) {C : Subring L}
    (hC : gen R G ≤ C) (h : ∀ z ∈ G, D x u z ∈ C) {z : L} (hz : z ∈ gen R G) : D x u z ∈ C := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, -, rfl⟩ | hy
    · rw [w165235]; exact C.zero_mem
    · exact h y hy
  | zero => have z := w165235 (x := x) (u := u) (0 : K); rw [map_zero] at z; rw [z]; exact C.zero_mem
  | one => rw [w324890]; exact C.zero_mem
  | add y z hy hz a b => rw [w717784 (hO y (hG hy)).1 (hO z (hG hz)).1]; exact C.add_mem a b
  | neg y hy a => rw [w949062 (hO y (hG hy)).1]; exact C.neg_mem a
  | mul y z hy hz a b =>
    rw [w079083 (hO y (hG hy)).1 (hO z (hG hz)).1]
    exact C.add_mem (C.mul_mem (hC hy) b) (C.mul_mem (hC (w394308 (hO z (hG hz)).2)) a)

theorem w986700 (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (hD : ∀ z ∈ O, D x u z ∈ O) (G : Finset L)
    (hG : gen R (G : Set L) ≤ O)
    (h : ∀ z ∈ O, ∃ σ ∈ gen R (G : Set L), σ ≠ 0 ∧ σ⁻¹ ∈ O ∧ σ * z ∈ gen R (G : Set L)) (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ O) : ∃ T : Finset L, 1 ∈ T ∧ s ⊆ T ∧ (∀ z ∈ T, z ∈ O) ∧
      ∀ z ∈ T, D x u z ∈ gen R (T : Set L) := by
  choose! σ h1 h2 h3 h4 using h
  obtain ⟨S, hS⟩ : ∃ S : Finset L, S = insert 1 (G ∪ s) := ⟨_, rfl⟩
  have w799368 : ∀ z ∈ S, z ∈ O := fun z hz => by
    rw [hS, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hz | hz
    exacts [O.one_mem, hG (w551681 hz), hs z hz]
  obtain ⟨T, hT⟩ : ∃ T : Finset L, T = S ∪ S.image fun z => (σ (D x u z))⁻¹ := ⟨_, rfl⟩
  have ST : S ⊆ T := hT ▸ Finset.subset_union_left
  have w938601 : G ⊆ S := fun z hz => by simp [hS, hz]
  have le : gen R (G : Set L) ≤ gen R (T : Set L) := w095858 le_rfl fun z hz => ST (w938601 hz)
  have inv : ∀ z ∈ S, (σ (D x u z))⁻¹ ∈ T := fun z hz =>
    hT ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  have a : ∀ z ∈ S, D x u z ∈ gen R (T : Set L) := fun z hz => by
    have m := hD z (w799368 z hz)
    have := Subring.mul_mem _ (w551681 (R := R) (inv z hz)) (le (h4 _ m))
    rwa [inv_mul_cancel_left₀ (h2 _ m)] at this
  refine ⟨T, ST (by simp [hS]), fun z hz => ST (by simp [hS, hz]), fun z hz => ?_, fun z hz => ?_⟩ <;>
    rcases Finset.mem_union.1 (hT ▸ hz) with hz' | hz'
  · exact w799368 z hz'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    exact h3 _ (hD y (w799368 y hy))
  · exact a z hz'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    have m := hD y (w799368 y hy)
    have e := w079083 (u := u) (hO _ (hG (h1 _ m))).1 (hO _ (h3 _ m)).1
    rw [mul_inv_cancel₀ (h2 _ m), w324890] at e
    have e' := eq_neg_of_add_eq_zero_left e.symm
    rw [← eq_inv_mul_iff_mul_eq₀ (h2 _ m)] at e'
    rw [e']
    exact Subring.mul_mem _ (w551681 hz) (Subring.neg_mem _ (Subring.mul_mem _ (w394308 (hO _ (h3 _ m)).2)
      (w049401 hO hG le (fun z hz => a z (w938601 hz)) (h1 _ m))))

omit [IsAlgClosed K] [w523590 K L] in
theorem w671133 {M : Submodule R L} (h : 1 ∈ M) : Monotone fun n : ℕ => M ^ n :=
  monotone_nat_of_le_succ fun n z hz => by
    rw [pow_succ, ← mul_one z]; exact Submodule.mul_mem_mul hz h

omit [IsAlgClosed K] [w523590 K L] in
theorem w159434 {M : Submodule R L} {a : K} (ha : a ∈ R) {z : L} (hz : z ∈ M) : algebraMap K L a * z ∈ M := by
  rw [← Algebra.smul_def]; exact M.smul_mem ⟨a, ha⟩ hz

omit [IsAlgClosed K] [w523590 K L] in
theorem w148252 {T : Set L} {M : Submodule R L} (h : 1 ∈ M) (hT : T ⊆ M) {z : L} (hz : z ∈ gen R T) :
    ∃ n : ℕ, z ∈ M ^ n := by
  induction hz using Subring.closure_induction with
  | mem y hy =>
    refine ⟨1, ?_⟩
    rw [pow_one]
    rcases hy with ⟨a, ha, rfl⟩ | hy
    · simpa using w159434 ha h
    · exact hT hy
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | one => exact ⟨1, by rwa [pow_one]⟩
  | add y z _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨m, b⟩ := b
    exact ⟨n + m, Submodule.add_mem _ (w671133 h (by omega) a) (w671133 h (by omega) b)⟩
  | neg y _ a => exact a.imp fun _ a => Submodule.neg_mem _ a
  | mul y z _ _ a b =>
    obtain ⟨n, a⟩ := a
    obtain ⟨m, b⟩ := b
    exact ⟨n + m, pow_add M n m ▸ Submodule.mul_mem_mul a b⟩

theorem w195284 (hu : u ≠ 0) (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (T : Finset L) (h1 : 1 ∈ T)
    (hT : ∀ z ∈ T, z ∈ O) (hD : ∀ z ∈ T, D x u z ∈ gen R (T : Set L)) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑T ⊆ Set.range w ∧ (∀ i, w i ∈ O) ∧
      (∀ i a a', q i a a' ∈ R) ∧ w528823 u (fun i => x.ev (w i)) q w := by
  obtain ⟨M, hM⟩ : ∃ M : Submodule R L, M = Submodule.span R (T : Set L) := ⟨_, rfl⟩
  have TM : (T : Set L) ⊆ M := hM ▸ Submodule.subset_span
  have m1 : 1 ∈ M := TM h1
  choose! N hN using fun z hz => w148252 m1 TM (hD z hz)
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ z ∈ T, D x u z ∈ M ^ (e + 1) :=
    ⟨T.sup N, fun z hz => w671133 m1 ((Finset.le_sup hz).trans (Nat.le_succ _)) (hN z hz)⟩
  have key : ∀ n : ℕ, ∀ z ∈ (T : Set L) ^ n, z ∈ O ∧ D x u z ∈ M ^ (n + (e + 1)) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [pow_zero, Set.mem_one] at hz
      rw [hz, w324890]
      exact ⟨O.one_mem, Submodule.zero_mem _⟩
    | succ n ih =>
      intro z hz
      rw [pow_succ'] at hz
      obtain ⟨t, ht, y, hy, rfl⟩ := hz
      obtain ⟨a, b⟩ := ih y hy
      refine ⟨O.mul_mem (hT t ht) a, ?_⟩
      rw [w079083 (hO t (hT t ht)).1 (hO y a).1]
      refine Submodule.add_mem _ ?_ (w159434 (hO y a).2 (w671133 m1 (by omega) (he t ht)))
      rw [show n + 1 + (e + 1) = n + (e + 1) + 1 by omega, pow_succ']
      exact Submodule.mul_mem_mul (TM ht) b
  have fin : ((T : Set L) ^ (e + 1)).Finite := by rw [← Finset.coe_pow]; exact Finset.finite_toSet _
  obtain ⟨n, w, -, hw⟩ := fin.fin_param
  have sp : M ^ (e + 1 + (e + 1)) = Submodule.span R (Set.range fun p : Fin n × Fin n => w p.1 * w p.2) := by
    rw [pow_add, hM, Submodule.span_pow, Submodule.span_mul_span, ← hw]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨(a, b), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩
  have k := fun i => key _ (w i) (hw ▸ Set.mem_range_self i)
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (sp ▸ (k i).2)
  refine ⟨n, w, fun i a a' => q i (a, a'), fun z hz => ?_, fun i => (k i).1, fun i a a' => (q i (a, a')).2,
    fun i => ?_⟩
  · rw [hw, pow_succ, ← one_mul z]
    exact Set.mul_mem_mul (Set.one_mem_pow h1) hz
  · have := hq i
    rw [Fintype.sum_prod_type] at this
    have e : ∑ a, ∑ a', (q i (a, a') : K) • (w a * w a') = D x u (w i) := this
    rw [e, D, mul_div_cancel₀ _ hu, w243281, add_sub_cancel]

theorem w215121 (hu : u ≠ 0) (hO : ∀ z ∈ O, x.1 z ≤ 1 ∧ x.ev z ∈ R) (hD : ∀ z ∈ O, D x u z ∈ O) (G : Finset L)
    (hG : gen R (G : Set L) ≤ O)
    (h : ∀ z ∈ O, ∃ σ ∈ gen R (G : Set L), σ ≠ 0 ∧ σ⁻¹ ∈ O ∧ σ * z ∈ gen R (G : Set L)) (s : Finset L)
    (hs : ∀ z ∈ s, z ∈ O) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ O) ∧
      (∀ i a a', q i a a' ∈ R) ∧ w528823 u (fun i => x.ev (w i)) q w := by
  obtain ⟨T, a, b, c, d⟩ := w986700 hO hD G hG h s hs
  obtain ⟨n, w, q, e, f⟩ := w195284 hu hO T a c d
  exact ⟨n, w, q, fun z hz => e (b hz), f⟩

end w439130.v240138.w692647.w678541
