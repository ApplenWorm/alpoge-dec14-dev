import P.M96061

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module

namespace w439130.w733592.w909801

section Point

variable {K F : Type} [Field K] [Field F]

theorem w557432 (z : v294081 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

theorem v854966 (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v939105 (z : v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem v621831 (z : v294081 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have w573381 := hk a
    simp only [v294081.val, h, ↓reduceDIte] at w573381
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp w573381.symm)

theorem w958761 {σ : Type} (z : v294081 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨v621831 z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [v854966 z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [v939105 z hP.1 (hx i), hP.2]⟩

end Point

theorem w399216 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} (Δ : w546665 Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem w170240 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.w388305 (r • y) w ↔ Δ.w388305 y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [w399216 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [w546665.w388305, key]

theorem w697177 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.w233150 (r • y) = Δ.w233150 y := by
  unfold w546665.w233150
  congr 1
  funext w
  rw [w170240 Δ y hr w]

theorem w239850 (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.w233150 y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end w439130.w733592.w909801

namespace w439130.w733592

open w909801

theorem w058618 : w284936 := by
  intro hap w389407 k K _ _ _ _ Y Δ p m e τ f q c w423081 hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (w239850 Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f w423081 ε hε
  obtain ⟨G, g, w941003, w748697, hG⟩ := w389407 k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, w941003, w748697, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy w986095 => ?_⟩
  obtain ⟨z, w650175, w579332, hzx⟩ := hG F y hy w986095
  have w970366 : c ∈ z.A := w650175 c (by simp)
  have w327357 : c⁻¹ ∈ z.A := w650175 _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => w650175 _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have w315725 : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have w846707 : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [w315725, h0, zero_smul]
  have w100591 : z.val c ≠ 0 := by
    intro h
    have w573381 := v939105 z w970366 w327357
    rw [mul_inv_cancel₀ hc, v511997, h, zero_mul] at w573381
    exact one_ne_zero w573381
  have w566506 : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [w315725, w399216 (hq i).1, ← (w958761 z w579332 Y.x hxA (q i)).2, (hq i).2,
      v939105 z w970366 (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [w566506, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ w846707) w100591), w315725,
    w697177 Δ _ w846707]
  exact hC F hd z (fun a ha => w650175 a (by simp [ha])) w579332

end w439130.w733592
