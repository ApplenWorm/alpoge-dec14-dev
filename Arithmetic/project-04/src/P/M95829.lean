import P.M91589

namespace w439130.w705092.v746865
open w772194

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem w282395 (φ : w703009 R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [w703009.val, ha]

private theorem w106800 (φ : w703009 R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [w282395 φ (R.mul_mem ha hb), w282395 φ ha, w282395 φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem w804544 (φ : w703009 R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, w282395 φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, w106800 φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem w706703 (φ : w703009 R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := w106800 φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [w282395 φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem w167018 {κ : Type} (g : κ → K) (f c : K) (h : w685947 k g f) :
    w685947 k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem w639608 : w334959 := by
  intro w700477 hcp k K _ _ _ _ n ξ t Δ Z w512847 ι _ g f hg hf hdom
  obtain ⟨-, hrange, w522544, w107972, w000881⟩ := hcp k K n ξ t Δ Z w512847
  set R := w894713 ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have w472162 : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have w264725 : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t S = δ ^ e * g i :=
    (w000881 f hf).and (Filter.eventually_all.2 fun i => w000881 (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := w264725.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := w700477 k K ι n ξ t Δ Z F G w512847 (by
    simp only [hF, hG]
    exact w167018 g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.v821038 ξ, φ.val t) ∈ Z.w715738 := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have w849748 : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (w107972 F).2 φ, hF, w106800 φ w849748 hf, w804544 φ hδ] at hB'
  have w003255 : (fun j => w021680 (w379750 (G j)) (φ.v821038 ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (w107972 (G j)).2 φ, hG, w106800 φ w849748 (hg j), w804544 φ hδ]
  rw [w003255] at hB'
  have w713276 : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := w706703 φ hδ w472162 w522544
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have w654061 : w142498 (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * w142498 (φ.v821038 g) := by
    simp only [w142498, w703009.v821038, norm_mul, mul_pow, Finset.mul_sum]
  rw [w654061, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' w713276

end w439130.w705092.v746865
