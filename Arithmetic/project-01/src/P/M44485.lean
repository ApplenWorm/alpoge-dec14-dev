import P.M34291
set_option autoImplicit false

noncomputable section
namespace w810138.w954241
open Matrix Complex Filter Topology Metric w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 w061024 w069117)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w978611 : w809048 := by
  intro _ w030712 g p _ _ R
  have e : ∀ J, w061024 (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = w061024 R.Hp J ⊗ₖ w061024 R.Hp J := fun J => by
    ext a b; simp [w061024]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.w832235 a ⊗ₖ 1 + 1 ⊗ₖ R.w832235 a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => w061024 R.Hp (w990159 y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : w768082 g × w768082 g => (w030712 g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.w107538 v h w]
    ext a b
    simp only [w069117, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem w590988 {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem w392221 {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem w216858 : w701942 := by
  intro w437290 ht w824431 g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := w437290 g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (w768082 g) (w768082 g)
  replace r1 : ∀ γ, R.ρ γ = w416691 γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (w392221 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.w832235 a = w411305 a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := w392221 (.refl _) a 1 (of (Function.curry x))
    have v := w392221 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((w768082 g × w768082 g) × w768082 g × w768082 g → ℝ) →ₗ[ℝ] w662671 g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => w590988 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := w824431 g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : w662671 g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => w590988 (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (w392221 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [w416691, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := w590988 (p := w869456 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ w869456 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize w990159 p.2.1 - w990159 q.2.1 = a at k ⊢
  have u := w392221 s (w411305 a) 1 (w678029 y)
  have v := w392221 s 1 (-w411305 a) (w678029 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-w411305 a)ᵀ.submatrix s s = w411305 a by ext x z; simp [w411305, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (w411305 a * w678029 y) (w678029 y * w411305 a)).symm.subst (motive := (· ∈ w869456 Λ)) k

section
variable (R : Type) [CommRing R]
theorem w192163 (γ δ : w467740 g) : w154094 R (γ * δ) = w154094 R γ * w154094 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem w081574 : w154094 R (1 : w467740 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w155566 (γ : w467740 g) : w154094 R γ⁻¹ * w154094 R γ = 1 := by rw [← w192163, inv_mul_cancel, w081574]
def w308431 (γ : w467740 g) : v460876 g R →ₐ[R] v460876 g R :=
  .ofLinearMap (LinearMap.mulRight R (w154094 R γ⁻¹) ∘ₗ LinearMap.mulLeft R (w154094 R γ)) (by simpa using w155566 R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (w154094 R γ⁻¹), w155566]
theorem w333832 (γ : w467740 g) (a : v460876 g R) : w308431 R γ⁻¹ (w308431 R γ a) = a := by
  simp [w308431, mul_assoc, ← mul_assoc (w154094 R γ⁻¹), w155566]
end
theorem w632741 (γ : w467740 g) {U U' : Set (v460876 g ℚ)} (h : ∀ a ∈ U, w308431 ℚ γ a ∈ U') {Y : v460876 g ℝ} (hY : Y ∈ w600514 U) :
    w308431 ℝ γ Y ∈ w600514 U' := w590988 (w308431 ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [w308431, w154094, Matrix.mul_apply]⟩)

theorem w037099 (γ : w467740 g) (a b : v460876 g ℝ) : (w308431 ℝ γ a * b).trace = (a * w308431 ℝ γ⁻¹ b).trace := by
  change (w154094 ℝ γ * a * w154094 ℝ γ⁻¹ * b).trace = (a * (w154094 ℝ γ⁻¹ * b * w154094 ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem v248192 {Γ : Subgroup (w467740 g)} {U : Set (v460876 g ℚ)} (h : ∀ a ∈ U, w468798.w306318 ℝ Γ a) {Y : v460876 g ℝ} (hY : Y ∈ w600514 U) :
    w468798.w059217 Γ Y := by
  let Ψ : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ → v460876 g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, w079641⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (w590988 (p := .span ℝ (w919917 ℝ '' (Γ : Set (w467740 g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (w919917 ℝ γ - w919917 ℝ 1) := funext fun b =>
        (v b).trans (by simp [w919917, w081574, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun w079641 b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem w896669 : w700561 := by
  intro w030712 mon w350338 w924829 g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, w570428, w074350, w809400, w888237⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := w924829 g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => w809400 p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show w040329 (sym p.2.1) = w990159 p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at w888237
  replace w570428 : ∀ q ∈ S, ∀ q' ∈ S, w990159 q.2.1 - w990159 q'.2.1 ∈ w398963 𝔫 := fun q a q' b => w570428 q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, w990159 (w468274 γ q.2).1 = w308431 ℝ γ (w990159 q.2.1) := fun γ q a => ((w030712 g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ w398963 𝔫, w308431 ℝ γ Y ∈ w398963 𝔫 := fun γ a Y => w632741 γ fun x hx => by
    refine w074350 (𝔫.comap (w308431 ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := w632741 γ⁻¹ (U' := {x | w308431 ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := w333832 ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (w570428 _ (hc.w050415 γ a q b) _ (hc.w050415 γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, w333832] at this
    exact this
  refine ⟨w990159 p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (w308431 ℝ γ (w990159 p.2.1 - A) - (w990159 p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => v248192 (fun a ha => ((w350338 g Γ).2 a (w888237 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (w570428 _ (hc.w050415 γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, w037099, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (w570428 q hq p hp) a1

def w760178 {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem w760178.v153197 [Fintype m] [Fintype n] (h : w760178 f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem w760178.r [Fintype m] [Fintype n] (h : w760178 f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem w760178.T (h : w760178 f A a) : w760178 f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem w760178.v121055 (h : w760178 f A a) (h' : w760178 f B b) : w760178 f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem w760178.w595371 (h : w760178 f A a) (h' : w760178 f B b) : w760178 (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem w347551 (c : Bool → v460876 g R) (j : Bool) : w760178 (v463679 j) (w322391 c) (c j) :=
  ⟨by ext; simp [w255899], fun p r x => by
    obtain ⟨i, q, rfl⟩ := w265540 r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [w255899, this, this.symm]⟩
end

theorem w328986 (w367541 : w468798.w153466) (γ : w467740 g) {v : w541248 g} (h : v ∈ w624951 g) : v089970 γ.1 (sym v) = sym (w177209 γ v) := by
  obtain ⟨a, -, b, -⟩ := (w367541 g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (w154094 ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem w319325 : w049762 := by
  intro w367541 _ w271599 w456038 w883369 g d e _ _ h S Γ ρ hc hH cn w283160 w816711
  obtain ⟨w747348, -, w583709, b⟩ := w271599 g
  choose π hπ using w747348
  have w842588 : ∀ j, Function.Injective (v463679 j : w768082 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (w613597.1 e).2, fun _ _ e => (w613597.1 e).2⟩
  have w165243 : ∀ p ∈ S, p.2.1 = w325479 fun j => w701003 j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := w283160.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => w583709 j (hH p a)
  have w521249 : ∀ p ∈ S, ∀ j, w760178 (v463679 j) (w990159 p.2.1) (w040329 (sym (w701003 j p.2.1))) := fun p a j =>
    ((congrArg w990159 (w165243 p a)).trans (B p a).2.1).symm ▸ w347551 (fun j => w990159 (w701003 j p.2.1)) j
  have w994206 : ∀ (γ : Γ) j, w760178 (v463679 j) γ.1.1 (ρ j γ).1 := fun γ j => (w283160.2 γ).symm ▸ w347551 _ j
  have bi : ∀ (γ : Γ) j, w760178 (v463679 j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ w994206 γ⁻¹ j
  have w595790 : ∀ (γ : Γ) j, w760178 (v463679 j) (w154094 ℝ γ.1) (w154094 ℝ (ρ j γ)) := fun γ j => by
    rw [w154094, w283160.2 γ, w295970 Int.cast Int.cast_zero]; exact w347551 _ j
  have w427540 : ∀ (γ : Γ) j Z, (w919917 ℝ γ.1 Z).submatrix (v463679 j) (v463679 j) = w919917 ℝ (ρ j γ) (Z.submatrix (v463679 j) (v463679 j)) := fun γ j Z => by
    rw [w919917, w919917, ← map_inv, ← (w595790 γ j).v153197 (w842588 j), ← (w595790 γ⁻¹ j).r (w842588 j)]; rfl
  have w747348 : ∀ j, w760178 (v463679 j) (1 : v460876 (g + g) ℝ) 1 := fun j => (w274934 g ℝ).map_one ▸ w347551 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact w583709 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.w050415 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (w328986 w367541 _ (w583709 j (hH p a))).symm⟩
    exact (congrArg (w701003 j) ((congrArg _ (w165243 p a)).trans ((B p a).2.2.1 _ _ (w283160.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (w574846 g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (w994206 γ j).1, Matrix.one_apply, (w842588 j).eq_iff] using w816711 γ γ.2 (v463679 j p) (v463679 j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have w399631 := fun j => (w842588 j).prodMap (w842588 j)
    have w925231 := fun j => ((((w521249 p hp j).v121055 (w521249 q hq j)).w595371 (w747348 j)).v121055 ((w747348 j).w595371 ((w521249 p hp j).v121055 (w521249 q hq j)).T))
    let Ψ : w662671 (g + g) ℝ →ₗ[ℝ] w662671 g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => w590988 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : w662671 (g + g) ℤ, y'.submatrix (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((w399631 j).prodMap (w399631 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (w869456 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (w456038 _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (v463679 j) (v463679 j)) (Prod.map (v463679 i) (v463679 i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, w416691, w416691, ← ((w994206 _ j).w595371 (bi _ j).T).v153197 (w399631 j), ← ((w994206 _ i).w595371 (bi _ i).T).r (w399631 i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((w925231 j).v153197 (w399631 j) _ _) ((w925231 i).r (w399631 i) _ _)).subst (motive := (· ∈ w869456 Λ)) k
  · obtain ⟨Z, w617143, w020316⟩ := w883369 _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (v463679 j) (v463679 j), fun γ => by rw [← w427540, w617143 _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := w020316 p hp
    let Ψ : v460876 (g + g) ℝ →ₗ[ℝ] v460876 g ℝ := ⟨⟨fun t => t.submatrix (v463679 j) (v463679 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := w347551 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (w322391 fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((w427540 ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (w521249 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (w842588 j) _ _) (t.v153197 (w842588 j) _ _)).subst (motive := (· ∈ U)) k

end w810138.w954241
