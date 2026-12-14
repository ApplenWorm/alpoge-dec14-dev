import P.M51755
import P.M27224
import P.M85154

namespace w826873

open RealInnerProductSpace Module Matrix

private theorem w536565 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace v415492

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : v415492 R V} {t : ℕ}
  [FiniteDimensional ℝ V]

theorem w179268.w334970 (h : F.w179268 t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), r ≤ t ∧ (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (w332908 t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.v059528 ht M
  choose χ hχ using fun l => h.w326537 ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = w991189 t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (w991189 t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ w991189 t * (w532063 t * (t + 2) ^ t) :=
    fun l k => by
      refine w536565 (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.w830272, mul_assoc (w991189 t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := w976084 (G := of fun l => c (χ l • s))
    (X := w532063 t * (t * (w991189 t * (w532063 t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = w991189 t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.w830272 (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.w830272, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [w991189, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, hr, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (w332908 t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, w332908]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end v415492

end w826873

namespace w595962

open Matrix w826873 w823596

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {t k g : ℕ}

private theorem w907116 : Computable w332908 := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := w686899.pow (w686899.add .id (.const 2)) .id
  have hd : Computable w991189 :=
    w686899.v038148 (w686899.mul (w686899.v038148 .id) (w686899.pow (w686899.add (w686899.mul .id .id) (.const 1)) .id))
  have hi : Computable w190135 := w686899.pow (w686899.add (w686899.mul (w686899.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable w532063 := w686899.mul (w686899.mul (.const 2) hi) (w686899.v038148 hi)
  exact w686899.mul (w686899.v038148 .id)
    (w686899.pow (w686899.add (w686899.mul hc (w686899.mul .id (w686899.mul (w686899.mul hd (w686899.mul hc hρ)) hρ))) (.const 1)) .id)

private theorem w662256 (t : ℕ) : t ≤ (w332908 t).factorial :=
  ((Nat.self_le_factorial t).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.self_le_factorial _)

theorem v431334.w207844 (hE : v431334 j E) (hκ : Fintype.card κ ≤ t) (hS : w687449 j E t)
    (he : e ∈ w731685 j) (w221971 : e * e = e) : ∃ r ≤ t * t, ∃ (x : Fin r → Matrix κ κ ℤ) (w : Matrix κ κ ℤ),
      (∀ i, x i ∈ w731685 j) ∧ (∀ i, x i * e = x i) ∧
        w * ∑ i, (x i)ᵀ * E * x i = (w332908 (t * t)).factorial • e := by
  obtain ⟨F, adjoint, norm⟩ := hE.w919438
  have w952553 : F.w179268 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (w731685 j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hr, hx, hw⟩ := w952553.w334970
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext w221971)
  refine ⟨r, hr, fun i => x i, w * E⁻¹, fun i => (x i).2, fun i => congrArg Subtype.val (hx i), ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
    using congrArg Subtype.val hw

theorem v431334.v275362 (hE : v431334 j E) {r : ℕ} {x : Fin r → Matrix κ κ ℤ}
    (hx : ∀ i, x i ∈ w731685 j) : (jᵀ * (∑ i, (x i)ᵀ * E * x i).map ((↑) : ℤ → ℝ)).PosSemidef := by
  change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
  rw [map_sum, Finset.mul_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have c : j * _ = _ * j := hx i j rfl
  convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x i)) using 1
  rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← transpose_mul, c, transpose_mul]
  rfl

theorem w836993.w226178 {P : Matrix (Fin g) κ ℂ} (p : w836993 P j) (he : e ∈ w731685 j) :
    ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P * e.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    have := congrFun (hx a) b
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using this⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key : ∀ Y : Matrix (Fin g) κ ℂ, Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y →
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := fun Y hY => by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, w132942, w132942, w132942,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.v193183 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  have c : j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j := he j rfl
  refine ⟨P * e.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← w715680, Matrix.mul_assoc, ← w132942, ← c, w132942, ← Matrix.mul_assoc, p.1,
    Matrix.smul_mul]

theorem w836993.w778602 {P : Matrix (Fin g) κ ℂ} (p : w836993 P j) (alt : Eᵀ = -E)
    (w059609 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef) (k₀ : k ≠ 0) {S : Matrix κ κ ℤ} (hS : S * E = k • 1) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      w242173.K.w421579 Ω ∧ N.det ≠ 0 ∧ N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = k • 1 := by
  have scale : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ),
      (k • (1 : Matrix ι ι ℤ)).map ((↑) : ℤ → ℝ) *ᵥ x = k • x := fun x => by
    change (Int.castRingHom ℝ).mapMatrix _ *ᵥ x = _
    rw [map_nsmul, map_one, smul_mulVec, one_mulVec]
  obtain ⟨Ω, N, C, w976298, hN, hP, hE⟩ := w756920 p alt (w008825 p.v806608 k₀ w059609 fun x y hy =>
    ⟨S *ᵥ y, by rw [← w735170, ← hy, mulVec_mulVec, ← w357599, hS, scale]⟩)
  refine ⟨Ω, N, C, S * (Cᵀ * -J (Fin g) ℤ), w976298, hN, hP, hE, ?_⟩
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  obtain ⟨j', p', -⟩ := w974556 w976298
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun m => ?_)
  obtain ⟨x, hx⟩ := p.2.2 (N *ᵥ w382696 Ω *ᵥ fun i => (m i : ℂ))
  have hx' : P *ᵥ (fun i => (x i : ℂ)) = N *ᵥ w382696 Ω *ᵥ fun i => (m i : ℂ) := hx
  rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, w600240] at hx'
  obtain rfl : C.map ((↑) : ℤ → ℝ) *ᵥ x = m := p'.2.1 (inj hx')
  change Matrix.map _ _ *ᵥ _ = Matrix.map _ _ *ᵥ _
  rw [scale, mulVec_mulVec, ← w357599, Matrix.mul_assoc C, Matrix.mul_assoc S, hE, hS, w357599,
    ← mulVec_mulVec, scale, mulVec_smul]

theorem w240621 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (w762839 : Q * M = 1)
    (hQ : ∀ z ∈ v610481 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ v610481 Ω) {j}
    (p : w836993 (w382696 Ω) j) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin h ⊕ Fin h) ℤ)
      (B : Matrix (Fin h ⊕ Fin h) (Fin r) ℤ) (P : Matrix (Fin g) (Fin r) ℂ), B * A ∈ w731685 j ∧ A * B = 1 ∧
        w836993 P (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) ∧
          M * P = w382696 Ω * B.map ((↑) : ℤ → ℂ) ∧ ∀ z, z ∈ Λ ↔ ∃ m : Fin r → ℤ, P *ᵥ ((↑) ∘ m) = z := by
  obtain ⟨e, w221971, he⟩ := p.w030040 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := w382696 Ω with hP
  have w955793 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w762839, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.v193183 ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [w715680, w715680, w357599, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, w955793]
  obtain ⟨r, A, B, w418024, AB⟩ := w022179 idem
  have eB : e * B = B := by rw [← w418024, Matrix.mul_assoc, AB, Matrix.mul_one]
  have w915428 : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← w357599, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have w443008 : w836993 (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [w132942, w132942, w715680, w715680, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← w357599, eB,
          ← mulVec_mulVec, w600240]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← w915428 x, ← w915428 y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← w600240, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793,
        ← mulVec_mulVec, hy', mulVec_mulVec, w762839, one_mulVec]
  refine ⟨r, A, B, _, w418024 ▸ w221971, AB, w443008, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← w357599, eB]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := w030019.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← w735170, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, w762839, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, w735170]
      exact hQ _ (w030019.2 ⟨_, rfl⟩)

theorem w941310 : w901188 := by
  refine ⟨fun t => w332908 (t * t), w907116.comp (w686899.mul .id .id),
    fun g h t Λ W j ht ⟨hW, M, Q, w762839, hQ, hM⟩ p hS => ?_⟩
  obtain ⟨j', p', hE⟩ := w974556 hW
  obtain rfl : j = j' := p.v193183 (p.1.trans p'.1.symm)
  obtain ⟨n, A, B, P, w221971, AB, w443008, w666651, w502884⟩ := w240621 w762839 hQ hM p
  obtain ⟨r, hr, x, w, hx, w379932, hw⟩ := hE.w207844 (by simpa [two_mul] using ht) hS w221971
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul])
  replace hr := hr.trans (w662256 _)
  have w059609 := hE.v275362 hx
  have k₀ := (w332908 (t * t)).factorial_ne_zero
  generalize (w332908 (t * t)).factorial = k at hr hw k₀ ⊢
  obtain ⟨G, hG⟩ : ∃ G, ∑ i, (x i)ᵀ * -J (Fin h) ℤ * x i = G := ⟨_, rfl⟩
  have alt : Gᵀ = -G := by simp [← hG, transpose_sum, mul_assoc]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hG, Finset.mul_sum]
    simp only [← mul_assoc, ← transpose_mul, w379932]
  rw [hG] at hw w059609
  obtain ⟨Ω, N, C, D, w976298, hN, hP, hC, w359147⟩ := w443008.w778602 (E := Bᵀ * G * B) (S := A * w * Aᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
    (by
      have := w059609.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
        ← w357599, AE, w357599, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]) k₀
    (by rw [Matrix.mul_assoc, AE, Matrix.mul_assoc, ← Matrix.mul_assoc w, hw, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, AB, Matrix.mul_one, AB])
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  have PD : P * D.map ((↑) : ℤ → ℂ) = k • (N * w382696 Ω) := by
    rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← w357599, w359147]
    change N * (_ * (Int.castRingHom ℂ).mapMatrix _) = _
    rw [map_nsmul, map_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  choose T hT using fun i => p.w226178 (hx i)
  refine ⟨Ω, N, w976298, hN, fun z hz => ?_, fun z hz => ?_, r, hr, fun i => k • (T i * M * N), fun i => x i * B * D,
    fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (w502884 _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, w735170] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := w030019.1 hz
    refine (w502884 _).2 ⟨D *ᵥ m, ?_⟩
    rw [← w735170, mulVec_mulVec, PD, mulVec_mulVec, smul_mulVec]
    rfl
  · rw [w357599, w357599, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc (T i) _ (B.map _),
      ← w666651, Matrix.mul_assoc (T i) _ (D.map _), Matrix.mul_assoc M, PD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have sum : ∑ i, (x i * B * D)ᵀ * -J (Fin h) ℤ * (x i * B * D) = Dᵀ * (Bᵀ * G * B) * D := by
      simp only [← hG, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, w359147, transpose_smul,
      transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← pow_two] at sum
    refine neg_injective ?_
    simpa only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg] using sum

end w595962
