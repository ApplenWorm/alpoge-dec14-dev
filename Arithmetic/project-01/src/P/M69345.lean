import P.M98114

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem w379283 {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem w163512 (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * w343542 x).map f = Y.map f * x ∧ (w343542 x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, w343542, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem w370271 (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ w000152 (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (w343542 B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (w163512 f Y B).2]
    simp [Matrix.trace]
  rw [w912168]
  exact ⟨fun h f => (w777873 U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem v249376 {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem w988667 (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ w000152 (C : Set (Matrix ι ι ℚ)))
    (w512847 : Z ∈ w000152 (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ w000152 (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY w512847
  rw [w000152, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, w932100 a b⟩

theorem w704041.v489398 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : w704041 E J) :
    Jᵀ * w343542 (w277309 E) = -(w343542 (w277309 E) * J) ∧ (Jᵀ * w343542 (w277309 E)).PosDef := by
  have e : ∀ x y, v407895 E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * w343542 (w277309 E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, v407895]
    congr 2
  have s : (Jᵀ * w343542 (w277309 E))ᵀ = Jᵀ * w343542 (w277309 E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (w343542 (w277309 E))ᵀ = w343542 (w277309 Eᵀ) from rfl, h.w313531, w269617,
    show w343542 (-w277309 E) = -w343542 (w277309 E) from map_neg w735801 (w277309 E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem w484307 (J : Matrix ι ι ℝ) : J ∈ w000152 (ev J : Set (Matrix ι ι ℚ)) :=
  (w370271 (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem w706163 {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : w343542 x ∈ w000152 U := Submodule.subset_span ⟨x, h, rfl⟩

theorem w460401 (J : Matrix ι ι ℝ) : w707904 J = w568142 (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => v249376 fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (w163512 f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (w163512 f J x).1)
  · rw [(w163512 f J x).1, (w163512 f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem w948207 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (w455305 : w704041 E J) : w344292 (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := w455305.v489398
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * w277309 E = w277309 E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(w163512 f _ _).1, Matrix.map_neg _ (map_neg f), (w163512 f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (w912168 (Subalgebra.toSubmodule (ev J)) _).1 (w988667 _ (w484307 J) (w988667 _ (w706163 hy) (w484307 J))) x h
  have e' : (w343542 x)ᵀ * w343542 (w277309 E) = w343542 (w277309 E) * w343542 y := (w932100 _ _).symm.trans ((congrArg w343542 e).trans (w932100 _ _))
  have e2 : (w343542 x)ᵀ * (Jᵀ * w343542 (w277309 E)) = -(Jᵀ * w343542 (w277309 E) * (J * (w343542 y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, w455305.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := w379283 p2 p2.inv fun h : w343542 x = 0 => x0 (w148765 (h.trans w735801.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (w343542 x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def w479769 : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨w427383, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem w578599 (J : Matrix ι ι ℝ) : (w000152 (ev J : Set (Matrix ι ι ℚ))).map w479769 ∈
    w470615 (w236842 J) (w011396 (w427383 (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, w706163 ?_, (w885636 _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := w542386 y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (w706163 hy)), w427383 z, ?_⟩)
    rw [w885636, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, w988667 _ (w484307 J) hx, (w049976 J x).symm⟩
  · rw [two_smul, w199386, w086039]
    exact add_mem (one_mem _) (one_mem _)

theorem w899036 (J : Matrix ι ι ℝ) {W} (h : W ∈ w470615 (w236842 J) (w011396 (w427383 (2 • (1 : Matrix ι ι ℤ))))) :
    (w000152 (ev J : Set (Matrix ι ι ℚ))).map w479769 ≤ W := by
  obtain ⟨w247127, w187560, w850106⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ w427383 (w343542 y) ∈ W :=
    ⟨((W.comap w479769).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (w000152 (U : Set (Matrix ι ι ℚ))).map w479769 := w247127.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : w011396 a = _ := w885636 (of fun i j => a (i, j))
    exact ⟨_, w706163 ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (w187560 _ ((hU y).1 hy))
      rw [w049976] at h2
      obtain rfl : Y = J * w343542 y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (w163512 f J y).1 ▸ (w370271 U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [w885636] at w850106
  have := k y hy _ ((hU _).2 w850106)
  rw [two_smul, w199386, w086039, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : v297605 := fun _ _ _ _ J w455305 => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (w484307 J), w460401 J,
  w948207 w455305, _, ⟨w578599 J, fun _ => w899036 J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end w230523
