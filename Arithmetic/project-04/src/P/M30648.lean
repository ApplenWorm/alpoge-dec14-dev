import P.M91589

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v746865
open w772194 (v506607 w984732 w492717)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma w293528 (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    w492717 ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [w492717]

private lemma w154366 (ξ : Fin n → K) (t : K) :
    w492717 ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [w492717]

private lemma w154883 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    w492717 ξ t (p + q) = w492717 ξ t p + w492717 ξ t q := by
  simp [w492717, Polynomial.eval₂_add]

private lemma w595895 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    w492717 ξ t (p * q) = w492717 ξ t p * w492717 ξ t q := by
  simp [w492717, Polynomial.eval₂_mul]

private lemma w112134 (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    w492717 ξ t (p * Polynomial.X) = w492717 ξ t p * t := by
  simp [w492717]

private lemma w700464 (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma w161747 (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma w856815 (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (w492717 ξ t S) - w492717 ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [w293528, w154366] using hξ a
  | add p q hp hq =>
    rw [w154883, map_add, Polynomial.derivative_add, w154883]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, w112134, w700464, w154883, w112134,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma w295069 (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma w557432 (φ : w703009 R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [w703009.val, h]

private lemma v854966 (φ : w703009 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [w557432 φ hx, w557432 φ hy, w557432 φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma v939105 (φ : w703009 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [w557432 φ hx, w557432 φ hy, w557432 φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma v204003 (φ : w703009 R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [w557432 φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma v767216 (φ : w703009 R) : φ.val (0 : K) = 0 := by
  simpa using v204003 φ 0

private lemma v511997 (φ : w703009 R) : φ.val (1 : K) = 1 := by
  simpa using v204003 φ 1

private def w316019 (D : Derivation k K K) (τ : v506607 n → w703009 R) (ζ : v506607 n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (w703009.val s ∘ τ) ζ (w984732 j) - (τ ζ).val (D s)

section w216952
variable (D : Derivation k K K) (τ : v506607 n → w703009 R) (ζ : v506607 n) (j : Fin n)

private lemma w365844 (c : k) : w316019 D τ ζ j (algebraMap k K c) = 0 := by
  have hf : w703009.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => v204003 (τ z) c
  simp [w316019, hf, v767216]

private lemma w403317 : w316019 D τ ζ j 0 = 0 := by
  simpa using w365844 D τ ζ j 0

private lemma w096994 : w316019 D τ ζ j 1 = 0 := by
  simpa using w365844 D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (w703009.val s ∘ τ) ζ) (w054985 : ∀ s ∈ R, D s ∈ R)
include hdiff w054985

private lemma w551969 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    w316019 D τ ζ j (x + y) = w316019 D τ ζ j x + w316019 D τ ζ j y := by
  have hf : w703009.val (x + y) ∘ τ = w703009.val x ∘ τ + w703009.val y ∘ τ :=
    funext fun z => v854966 (τ z) hx hy
  simp only [w316019]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, v854966 _ (w054985 x hx) (w054985 y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma w594848 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    w316019 D τ ζ j (x * y) = (τ ζ).val x * w316019 D τ ζ j y + (τ ζ).val y * w316019 D τ ζ j x := by
  have hf : w703009.val (x * y) ∘ τ = (w703009.val x ∘ τ) * (w703009.val y ∘ τ) :=
    funext fun z => v939105 (τ z) hx hy
  simp only [w316019]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    v854966 _ (R.mul_mem hx (w054985 y hy)) (R.mul_mem hy (w054985 x hx)), v939105 _ hx (w054985 y hy),
    v939105 _ hy (w054985 x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma w770812 {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, w316019 D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : w316019 D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact w365844 D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [w551969 D τ ζ j hdiff w054985 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [w594848 D τ ζ j hdiff w054985 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma w606530 (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, w316019 D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (w107972 : ∀ S : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    w316019 D τ ζ j (w492717 ξ t S) = (τ ζ).val (w492717 ξ t (Polynomial.derivative S)) * w316019 D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [w293528, w154366, hξ, v767216]
  | add p q hp hq =>
    rw [w154883, w551969 D τ ζ j hdiff w054985 (w107972 p) (w107972 q), hp, hq, Polynomial.derivative_add,
      w154883, v854966 _ (w107972 _) (w107972 _)]
    ring
  | monomial m a ih =>
    have hp := w107972 (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, w112134, w594848 D τ ζ j hdiff w054985 hp ht, ih, w700464,
      w154883, w112134, v854966 _ (R.mul_mem (w107972 _) ht) hp, v939105 _ (w107972 _) ht]
    ring

end w216952

theorem w767048 : w219627 := by
  intro w228464 w502124 k K _ _ _ _ n ξ t Δ Z w512847 D hD
  obtain ⟨-, -, hδ, w107972, -⟩ := w228464 k K n ξ t Δ Z w512847
  obtain ⟨-, -, w245098⟩ := w502124 k K n ξ t Δ Z w512847
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := w512847
  set δ := MvPolynomial.aeval ξ Δ with w930953
  have w107972 : ∀ S, w492717 ξ t S ∈ w894713 ξ t Δ := fun S => (w107972 S).1
  have ht : t ∈ w894713 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ w894713 ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ w894713 ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ w894713 ξ t Δ := Algebra.subset_adjoin
  have hP0 : w492717 ξ t P = 0 := (hdvd P).2 dvd_rfl
  have w358853 : w492717 ξ t b * w492717 ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (w492717 ξ t) hab
    rwa [w154883, w595895, w595895, hP0, mul_zero, zero_add, w293528] at this
  have w108570 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : w492717 ξ t (Polynomial.derivative P) * (w492717 ξ t b * δ⁻¹) = 1 := by
    rw [← w108570, ← w358853]
    ring
  have w054985 : ∀ j, ∀ s ∈ w894713 ξ t Δ, D j s ∈ w894713 ξ t Δ := by
    intro j
    have w258240 : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ w894713 ξ t Δ := fun a =>
      w161747 (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (w295069 ξ a)
    have w378312 : D j t ∈ w894713 ξ t Δ := by
      have h := w856815 (D j) ξ t w258240 ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(w492717 ξ t (Polynomial.derivative P) * D j t) * (w492717 ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (w107972 b) hinv))
    have w219030 : D j δ⁻¹ ∈ w894713 ξ t Δ := by
      have h := congrArg (D j) w108570
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * w108570
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (w258240 Δ))
    intro s hs
    refine w161747 (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact w378312
    · exact w219030
    · simpa using w258240 (MvPolynomial.X i)
  intro s hs j
  refine ⟨w054985 j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ w894713 ξ t Δ, DifferentiableAt ℂ (w703009.val s ∘ τ) ζ := fun s hs =>
    ((w245098 s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, w316019 (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have w000881 : w703009.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : v506607 n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have w424751 : (fun z : v506607 n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [w316019]
    rw [w000881.fderiv_eq, w424751, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [w984732, v511997]
    · simp [w984732, h, v767216]
  have w724196 : ∀ a, w316019 (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    w770812 (D j) τ ζ j hdiff (w054985 j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (w295069 ξ a)
  have w563614 : (τ ζ).val (w492717 ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [v939105 _ (w107972 _) (Subalgebra.mul_mem _ (w107972 b) hinv), h0, zero_mul, v511997] at this
    exact zero_ne_one this
  have hdt : w316019 (D j) τ ζ j t = 0 := by
    have h := w606530 (D j) τ ζ j hdiff (w054985 j) ξ t w724196 w107972 ht P
    rw [hP0, w403317 (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left w563614
  have w184692 : w316019 (D j) τ ζ j δ⁻¹ = 0 := by
    have w899938 : δ ∈ w894713 ξ t Δ := Algebra.adjoin_le hrange (w295069 ξ Δ)
    have h := w594848 (D j) τ ζ j hdiff (w054985 j) w899938 hinv
    rw [w108570, w096994 (D j) τ ζ j, w724196 Δ, mul_zero, add_zero] at h
    have w576830 : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val w108570
      rw [v939105 _ w899938 hinv, h0, zero_mul, v511997] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left w576830
  have w264725 := w770812 (D j) τ ζ j hdiff (w054985 j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, w184692, hξ i]) hs
  exact sub_eq_zero.1 w264725

end w439130.w705092.v746865
