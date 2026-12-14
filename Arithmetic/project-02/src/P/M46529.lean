import P.M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ : A} {b : Fin k → A}

theorem w851885 {T : ℂ} {x : A →ₐ[ℂ] ℂ} (hx : x ∈ w715738 φ T) (q : Fin k → ℂ[X]) (h : Fin k → A) :
    x (∑ a, aeval φ (q a) * h a) = ∑ a, (q a).eval T * x (h a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, w801214, show x φ = T from hx]

theorem v359387.w092355 (hb : v359387 φ b) {q q' : Fin k → ℂ[X]}
    (h : ∑ a, aeval φ (q a) * b a = ∑ a, aeval φ (q' a) * b a) : q = q' := by
  exact (hb _).unique rfl h

theorem v359387.w227578 (hb : v359387 φ b) (h : Fin k → A) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ[X], ∀ a, h a = ∑ a', aeval φ (M a a') * b a' := by
  choose M hM using fun a => (hb (h a)).exists
  exact ⟨Matrix.of M, hM⟩

theorem w311384 {T : ℂ} (hk : 0 < k) (hT : (w715738 φ T).ncard = k) :
    ∃ w : Fin k → A →ₐ[ℂ] ℂ, Function.Injective w ∧ range w = w715738 φ T := by
  have hfin : (w715738 φ T).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have : Finite (w715738 φ T) := hfin
  let e : w715738 φ T ≃ Fin k := Finite.equivFinOfCardEq hT
  refine ⟨fun i => e.symm i, Subtype.val_injective.comp e.symm.injective, ?_⟩
  rw [show (fun i => (e.symm i).1) = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]

theorem v359387.v121621 (hb : v359387 φ b) {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hw : Function.Injective w)
    (hT : ∀ i, w i ∈ w715738 φ T) : (Matrix.of fun i a => w i (b a)).det ≠ 0 := by
  intro h0
  obtain ⟨l, hl, hV⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp w hw
  refine hl (funext (Fintype.linearIndependent_iff.1 hli l (LinearMap.ext fun y => ?_)))
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ i, l i * w i (b a) = 0 := fun a => congrFun hV a
  have h2 : ∀ i, w i y = ∑ a, (q a).eval T * w i (b a) := fun i => by rw [hq, w851885 (hT i)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem v359387.w174208 (hb : v359387 φ b) {T : ℂ} (hk : 0 < k) (hT : (w715738 φ T).ncard = k) {c : Fin k → ℂ}
    (h : ∀ x ∈ w715738 φ T, ∑ a, c a * x (b a) = 0) : c = 0 := by
  obtain ⟨w, hw, hr⟩ := w311384 hk hT
  have hm : ∀ i, w i ∈ w715738 φ T := fun i => hr ▸ mem_range_self i
  refine Matrix.eq_zero_of_mulVec_eq_zero (hb.v121621 hw hm) (funext fun i => ?_)
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm, Pi.zero_apply] using h _ (hm i)

theorem v937275 {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hT : ∀ i, w i ∈ w715738 φ T) {h : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a, h a = ∑ a', aeval φ (N a a') * b a') :
    (Matrix.of fun i a => w i (h a)).det = N.det.eval T * (Matrix.of fun i a => w i (b a)).det := by
  have h1 : (Matrix.of fun i a => w i (h a)) =
      (Matrix.of fun i a => w i (b a)) * ((evalRingHom T).mapMatrix N).transpose := by
    ext i a
    rw [Matrix.of_apply, hN, w851885 (hT i), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, mul_comm, coe_evalRingHom]

theorem w666029 {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hw : Function.Injective w) (hT : range w = w715738 φ T)
    (h : Fin k → A) : v376252 φ h T = (Matrix.of fun i a => w i (h a)).det ^ 2 := by
  have h1 : (Matrix.of fun a a' => ∑ᶠ x ∈ w715738 φ T, x (h a) * x (h a')) =
      (Matrix.of fun i a => w i (h a)).transpose * Matrix.of fun i a => w i (h a) := by
    ext a a'
    rw [Matrix.of_apply, ← hT, finsum_mem_range hw, finsum_eq_sum_of_fintype, Matrix.mul_apply]
    rfl
  rw [v376252, h1, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem v359387.w188318 (hb : v359387 φ b) {T : ℂ} (hk : 0 < k) (hT : (w715738 φ T).ncard = k) :
    v376252 φ b T ≠ 0 := by
  obtain ⟨w, hw, hr⟩ := w311384 hk hT
  rw [w666029 hw hr]
  exact pow_ne_zero _ (hb.v121621 hw fun i => hr ▸ mem_range_self i)

theorem w932788 {v : Fin k → A} {y : A} {N : Matrix (Fin k) (Fin k) ℂ[X]} {q : Fin k → ℂ[X]}
    (w573381 : ∀ a, v a = ∑ a', aeval φ (N a a') * b a') (hy : y = ∑ a', aeval φ (q a') * b a') :
    aeval φ N.det * y = ∑ i, aeval φ (N.updateRow i q).det * v i := by
  have h1 : ∀ a', N.det * q a' = ∑ i, (N.updateRow i q).det * N i a' := fun a' => by
    have h := congrFun (Matrix.mulVec_cramer N.transpose q) a'
    rw [Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply, mul_comm]
  simp only [w573381, hy, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [h1, map_sum, Finset.sum_mul]

theorem w898936 {s : Set (A →ₐ[ℂ] ℂ)} (hs : s.Finite) {x : A →ₐ[ℂ] ℂ} (hx : x ∉ s) :
    ∃ y, x y = 1 ∧ ∀ x' ∈ s, x' y = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, map_one x, fun _ h => h.elim⟩
  | @insert x₁ s _ _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih fun h => hx (mem_insert_of_mem _ h)
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 fun h : x = x₁ => hx (h ▸ mem_insert _ _)
    refine ⟨y * (algebraMap ℂ A (x z - x₁ z)⁻¹ * (z - algebraMap ℂ A (x₁ z))), ?_, ?_⟩
    · simp [hy, inv_mul_cancel₀ (sub_ne_zero.2 hz)]
    · rintro x' (rfl | h)
      · simp
      · simp [hy' x' h]

end w439130.w705092.w742786
