import Mathlib

set_option autoImplicit false

noncomputable section
namespace w228282.w129794
open Matrix Complex Module

variable {l m n : Type}

def v657442 (K : Type) [Field K] (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))

section
variable {K : Type} [Field K] [CharZero K]

theorem v228444 (f : K →ₗ[ℚ] ℚ) (t : K) (q : ℚ) : f (t * q) = f t * q := by
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem w562963 [Fintype m] (f : K →ₗ[ℚ] ℚ) (Y : Matrix l m K) (A : Matrix m n ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map f = Y.map f * A := by
  ext
  simp [Matrix.mul_apply, v228444]

theorem w731311 [Fintype m] (f : K →ₗ[ℚ] ℚ) (A : Matrix l m ℚ) (Y : Matrix m n K) :
    (A.map (Rat.cast : ℚ → K) * Y).map f = A * Y.map f := by
  ext
  simp only [Matrix.mul_apply, map_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, v228444, mul_comm]

theorem w072073 (f : K →ₗ[ℚ] ℚ) (t : K) (A : Matrix m n ℚ) : (t • A.map (Rat.cast : ℚ → K)).map f = f t • A := by
  ext
  simp [v228444]

theorem w094216 [Finite m] [Finite n] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n K} :
    x ∈ v657442 K U ↔ ∀ f : K →ₗ[ℚ] ℚ, x.map f ∈ U := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨A, a, rfl⟩ := h
      intro f
      have := w072073 f 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ a
    | zero => exact fun f => by rw [Matrix.map_zero _ (map_zero f)]; exact zero_mem U
    | add x y _ _ a b => exact fun f => by rw [Matrix.map_add _ (map_add f)]; exact add_mem (a f) (b f)
    | smul t x _ a => exact fun f => a (f ∘ₗ LinearMap.mulLeft ℚ t)
  · intro h
    cases nonempty_fintype (m × n)
    let b := Basis.ofVectorSpace ℚ K
    have e : x = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support,
        b i • (x.map (b.coord i)).map (Rat.cast : ℚ → K) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (x p q), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (p, q))) _ (by simp), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

theorem w884038 [Finite m] [Finite n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} :
    A.map (Rat.cast : ℚ → K) ∈ v657442 K U ↔ A ∈ U := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨A, h, rfl⟩⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have := w072073 f 1 A
  rw [one_smul, hf, one_smul] at this
  exact this ▸ w094216.1 h f

theorem w474599 [Finite m] [Finite n] (U : Submodule ℚ (Matrix m n ℚ)) : finrank K (v657442 K U) = finrank ℚ U := by
  let b := Module.finBasis ℚ U
  have e : v657442 K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, a, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => (b.repr ⟨A, a⟩ i : ℚ), ?_⟩
      ext p q
      have := congrArg (fun x : U => ((x.1 p q : ℚ) : K)) (b.sum_repr ⟨A, a⟩)
      simpa [Matrix.sum_apply, -Basis.sum_repr] using this
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).2, rfl⟩
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  refine Fintype.linearIndependent_iff.2 fun t ht i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  refine Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => f (t i)) (Subtype.ext ?_) i
  ext p q
  have := congrArg f (congrFun (congrFun ht p) q)
  simpa [Matrix.sum_apply, v228444] using this
end

theorem w102652 {K M N P : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] (f : M →ₗ[K] N →ₗ[K] P) {s : Set M} {t : Set N} {W : Submodule K P}
    (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ W) : ∀ x ∈ Submodule.span K s, ∀ y ∈ Submodule.span K t, f x y ∈ W :=
  Submodule.map₂_le.1 (by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨x, a, y, b, rfl⟩
    exact h x a y b)

theorem w160387 {K M P : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P] (f : M →ₗ[K] P)
    {s : Set M} {W : Submodule K P} (h : ∀ x ∈ s, f x ∈ W) : ∀ x ∈ Submodule.span K s, f x ∈ W :=
  show Submodule.span K s ≤ W.comap f from Submodule.span_le.2 h

theorem w130644 [Finite m] [Finite n] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℂ} :
    x ∈ v657442 ℂ U ↔ x.map re ∈ v657442 ℝ U ∧ x.map im ∈ v657442 ℝ U := by
  simp only [w094216]
  refine ⟨fun h => ⟨fun f => h (f ∘ₗ reLm.restrictScalars ℚ), fun f => h (f ∘ₗ imLm.restrictScalars ℚ)⟩,
    fun h f => ?_⟩
  convert add_mem (h.1 (f ∘ₗ ofRealCLM.toLinearMap.restrictScalars ℚ))
    (h.2 (f ∘ₗ LinearMap.mulRight ℚ I ∘ₗ ofRealCLM.toLinearMap.restrictScalars ℚ)) using 1
  ext p q
  simp [← map_add]

theorem w755921 [Fintype m] [DecidableEq m] [Finite n] (j : Matrix m m ℝ) (hj : j * j = -1) (W : Submodule ℝ (Matrix m n ℝ))
    (E : Submodule ℂ (Matrix m n ℂ)) (h : ∀ x, x ∈ E ↔ x.map re ∈ W ∧ j.map ofReal * x = -I • x) :
    2 * finrank ℂ E = finrank ℝ W := by
  let φ : E →ₗ[ℝ] W :=
    { toFun := fun x => ⟨x.1.map re, ((h _).1 x.2).1⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun t x => by ext; simp }
  rw [← finrank_real_of_complex]
  refine (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun x k => ?_, fun p => ?_⟩).finrank_eq
  · have w456038 : ∀ a b, (x.1 a b).re = 0 := fun a b => congrFun (congrFun (congrArg Subtype.val k) a) b
    ext a b
    have := congrArg re (congrFun (congrFun ((h _).1 x.2).2 a) b)
    refine Complex.ext (w456038 a b) ?_
    simpa [Matrix.mul_apply, w456038] using this.symm
  · have e : (p.1.map ofReal + I • (j * p.1).map ofReal).map re = p.1 := by ext; simp
    refine ⟨⟨p.1.map ofReal + I • (j * p.1).map ofReal, (h _).2 ⟨by rw [e]; exact p.2, ?_⟩⟩, Subtype.ext e⟩
    have mm : ∀ y : Matrix m n ℝ, j.map ofReal * y.map ofReal = (j * y).map ofReal := fun y =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [Matrix.mul_add, Matrix.mul_smul, mm, mm, ← Matrix.mul_assoc, hj, Matrix.neg_mul, Matrix.one_mul]
    ext
    apply Complex.ext <;> simp

theorem w056726 (G : ℕ) (E : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ)) (h : ∀ x, x ∈ E ↔ x.IsSymm) :
    finrank ℂ E = G * (G + 1) / 2 := by
  let φ : (Sym2 (Fin G) → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ :=
    { toFun := fun f => Matrix.of fun a b => f s(a, b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have e : E = LinearMap.range φ := Submodule.ext fun x => (h x).trans
    ⟨fun k => ⟨Sym2.lift ⟨fun a b => x a b, fun a b => k.apply b a⟩, rfl⟩, by
      rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun a b => congrArg f Sym2.eq_swap⟩
  rw [e, LinearMap.finrank_range_of_inj (f := φ) fun f f' k => funext fun p => Sym2.inductionOn p fun a b =>
    congrFun (congrFun k a) b, finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

theorem w498219 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {k : E → Matrix n n ℂ}
    {w : E} (h : ∀ p q, AnalyticAt ℂ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q : n) :
    AnalyticAt ℂ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℂ) :=
    { carrier := {f | AnalyticAt ℂ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : Matrix n n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℂ := fun y => (Pi.evalRingHom (fun _ => ℂ) y).comp R.subtype
  have h1 : AnalyticAt ℂ (fun y => (k y).det) w :=
    AnalyticAt.congr H.det.2 (Filter.Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)

theorem w713837 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype n]
    {Φ k : E → Matrix n n ℂ} (L : E →ₗ[ℂ] Matrix n n ℂ) {w : E} (h : ∀ p q, DifferentiableAt ℂ (fun y => k y p q) w)
    (e : ∀ᶠ y in nhds w, Φ y = Φ w + L (y - w) * k y) (z : E) :
    Matrix.of (fderiv ℂ (fun y i j => Φ y i j) w z) = L z * k w := by
  let M : n → n → E →L[ℂ] ℂ := fun p q => LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q ∘ₗ L)
  have d : ∀ i j, HasFDerivAt (fun y => Φ y i j) (∑ p, k w p j • M i p) w := fun i j => by
    have := (HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => ((M i p).hasFDerivAt.sub_const (M i p w)).fun_mul
      (h p j).hasFDerivAt).const_add (Φ w i j)
    refine (this.congr_fderiv (by ext z; simp)).congr_of_eventuallyEq (e.mono fun y hy => ?_)
    refine (congrFun (congrFun hy i) j).trans ?_
    simp only [← map_sub]
    rfl
  rw [(hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => d i j).fderiv]
  ext i j
  simp [M, Matrix.mul_apply, mul_comm]

end w228282.w129794
