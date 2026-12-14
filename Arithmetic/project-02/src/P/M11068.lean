import P.M77699
import P.M14432
import P.M16882
import P.M69269
import P.M29780

namespace w595962

open Matrix w826873 Module RealInnerProductSpace MatrixOrder

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {a : Matrix κ' κ ℤ} {d k t : ℕ}

def w821198 (j : Matrix κ κ ℝ) (j' : Matrix κ' κ' ℝ) : AddSubgroup (Matrix κ' κ ℤ) where
  carrier := {a | a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, ha]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem w660603 {w976281 : Type} [Fintype w976281] {j'' : Matrix w976281 w976281 ℝ} {b : Matrix w976281 κ' ℤ}
    (hb : b ∈ w821198 j' j'') (ha : a ∈ w821198 j j') : b * a ∈ w821198 j j'' :=
  show Matrix.map _ _ * j = j'' * Matrix.map _ _ by
    rw [w357599, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

theorem w610503 {a : Matrix κ κ ℤ} : a ∈ w821198 j j ↔ a ∈ w731685 j :=
  ⟨fun h _ e => e ▸ h.symm, fun h => (h j rfl).symm⟩

omit [DecidableEq κ'] in
theorem v431334.w267438 (h : v431334 j E) (ha : a ∈ w821198 j j')
    (E' : Matrix κ' κ' ℤ) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * (E⁻¹ * aᵀ * E').map ((↑) : ℤ → ℝ) =
      (a.map ((↑) : ℤ → ℝ))ᵀ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) := by
  rw [Matrix.mul_assoc, ← w357599, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h.w650114,
    w357599, transpose_map, ← Matrix.mul_assoc, ← transpose_mul, ha, transpose_mul,
      Matrix.mul_assoc]

theorem v431334.w084155 (h : v431334 j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * j = E.map (↑) := by
  rw [← h.positive.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose,
    ← transpose_map, h.alternating, Matrix.map_neg _ Int.cast_neg, mul_assoc, h.square, neg_mul_neg,
      mul_one]

theorem v431334.w181385 (h : v431334 j E) (h' : v431334 j' E')
    (ha : a ∈ w821198 j j') :
    E⁻¹ * aᵀ * E' ∈ w821198 j' j := by
  have u := (isUnit_iff_isUnit_det _).1 h.positive.isUnit
  change Matrix.map _ _ * j' = j * Matrix.map _ _
  rw [← nonsing_inv_mul_cancel_left _ (_ * j') u, ← nonsing_inv_mul_cancel_left _ (j * _) u,
    ← Matrix.mul_assoc _ _ j',
    h.w267438 ha, ← Matrix.mul_assoc _ j, h.w084155, Matrix.mul_assoc _ _ j',
      h'.w084155,
    ← w357599, Matrix.mul_assoc E⁻¹, mul_nonsing_inv_cancel_left _ _ h.w650114,
      w357599,
    transpose_map]

theorem v431334.v406155 (h : v431334 j E) (h' : v431334 j' E')
    (a : Matrix κ' κ ℤ) :
    E'⁻¹ * (E⁻¹ * aᵀ * E')ᵀ * E = a := by
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, h.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h.w650114])
  rw [transpose_mul, transpose_mul, transpose_transpose, inv, h'.alternating, Matrix.mul_neg,
    Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ h'.w650114,
    nonsing_inv_mul_cancel_right _ _ h.w650114]

theorem v431334.w252295 (h : v431334 j E) (h' : v431334 j' E') :
    ∃ ι : w821198 j j' →+ EuclideanSpace ℝ (κ × κ'), Function.Injective ι ∧
      ∀ a b, ⟪ι a, ι b⟫ = (E⁻¹ * b.1ᵀ * E' * a.1).trace := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive
  obtain ⟨W, w406260, hW⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h'.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU hW
  let f (a : w821198 j j') := W * a.1.map ((↑) : ℤ → ℝ) * (U⁻¹).val
  refine ⟨.mk' (fun a => WithLp.toLp 2 fun x => f a x.2 x.1) fun a b => ?_, fun a b e => ?_,
    fun a b => ?_⟩
  · ext x
    simp [f, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add]
  · have e' : f a = f b := Matrix.ext fun x y => congrFun (congrArg WithLp.ofLp e) (y, x)
    have := congrArg (W⁻¹ * · * U.val) e'
    simp only [f, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 w406260)] at this
    exact Subtype.ext (map_injective Int.cast_injective this)
  · have e := h.w267438 b.2 E'
    rw [hU, hW] at e
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ℝ) = (X.map (↑)).trace := by simp [trace]
    have : (f b)ᵀ * f a = U.val * (E⁻¹ * b.1ᵀ * E' * a.1).map ((↑) : ℤ → ℝ) * (U⁻¹).val := by
      rw [w357599, ← Matrix.one_mul U.val, ← transpose_one, ← U.mul_inv,
        transpose_mul U.val,
        mul_assoc _ _ U.val, Matrix.mul_assoc _ (_ * U.val), ← Matrix.mul_assoc (_ * U.val), e]
      simp only [f, transpose_mul, Matrix.mul_assoc]
    replace this := congrArg trace this
    rw [trace_mul_cycle U.val, Units.inv_mul, one_mul] at this
    rw [t, ← this]
    simp [PiLp.inner_apply, Fintype.sum_prod_type, trace, mul_apply]

theorem v431334.w124169 (h : v431334 j E) (h' : v431334 j' E')
    (dual : w071226 j' d) (d₀ : d ≠ 0)
    (k₀ : k ≠ 0) (ht : Fintype.card κ * Fintype.card κ' ≤ t) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (hA : A ∈ w821198 j' j) (hB : B ∈ w821198 j j') (AB : A * B = k • 1) :
    ∃ r ≤ t, ∃ a : Fin r → Matrix κ' κ ℤ, (∀ i, a i ∈ w821198 j j') ∧
      (∀ i, (E⁻¹ * (a i)ᵀ * E' * a i).trace ≤ (d * k * w532063 t) ^ 2) ∧
        ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0 := by
  obtain ⟨ι, inj, inner⟩ := h.w252295 h'
  obtain ⟨n, n₀, hn⟩ := w664799 (t := t) (ι := ι) (d := d * k) (by simpa using ht)
    (fun m m₀ => by
      have pos := real_inner_self_pos.2 ((map_ne_zero_iff ι inj).2 m₀)
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      rw [inner] at pos ⊢
      exact_mod_cast pos) (mul_ne_zero d₀ k₀) (fun φ => by
      obtain ⟨b, hb⟩ :=
        dual (φ.comp (.mk' (fun x => ⟨_, w660603 (w610503.2 x.2) hB⟩) fun x y =>
        Subtype.ext (Matrix.add_mul ..)))
      refine ⟨⟨_, h'.w181385 h (w660603 hA (w610503.2 b.2))⟩, fun m => ?_⟩
      have e := hb ⟨_, w610503.1 (w660603 m.2 hA)⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
        show (⟨_, _⟩ : w821198 j j') = k • m from Subtype.ext (by
        simp only [Matrix.mul_assoc, AB, Matrix.mul_smul, Matrix.mul_one,
          AddSubgroupClass.coe_nsmul]),
        map_nsmul, Matrix.mul_assoc, trace_mul_comm] at e
      rw [inner, h'.v406155 h, e]
      simp [mul_assoc]) ⟨B, hB⟩
  let c : w821198 j j' →+ Matrix κ' κ ℝ :=
    (Int.castAddHom ℝ).mapMatrix.comp (w821198 j j').subtype
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (c '' {b | ‖ι b‖ ≤ (d * k * w532063 t : ℕ)})
  choose a short ha using mem
  refine ⟨_, (Submodule.finrank_le _).trans (by simpa [finrank_matrix, mul_comm] using ht), fun i =>
    a i,
    fun i => (a i).2, fun i => ?_, fun x hx => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (short i) 2
    rw [← real_inner_self_eq_norm_sq, inner] at this
    exact_mod_cast this
  · have all : ∀ X ∈ Submodule.span ℝ (Set.range f), X *ᵥ x = 0 := fun X hX =>
      (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℝ ℝ).flip x))).2
        (Set.range_subset_iff.2 fun i => ha i ▸ hx i) hX
    have zero := all (c (n • ⟨B, hB⟩))
      ((AddSubgroup.closure_le ((Submodule.span ℝ _).toAddSubgroup.comap c)).2
      (fun b hb => span.ge (Submodule.subset_span ⟨b, hb, rfl⟩)) hn)
    rw [map_nsmul, smul_mulVec, smul_eq_zero_iff_right n₀] at zero
    have e := congrArg (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (show B.map ((↑) : ℤ → ℝ) *ᵥ x = 0 from zero)
    have one : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
      (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
    simpa only [mulVec_mulVec, ← w357599, AB, one, smul_mulVec, one_mulVec, mulVec_zero,
      smul_eq_zero_iff_right k₀] using e

end w595962

namespace w595962

open Matrix w826873 Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem w836993.w848485 {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}
    (p : w836993 P j)
    (p' : w836993 P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ w821198 j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun
      (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ →
    ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ →
        ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, w132942, w132942,
      w132942,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul,
        ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.v193183 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
      Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← w715680, Matrix.mul_assoc, ← w132942, ha, w132942,
    ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem v431334.v855592 (hE : v431334 j E) (w745764 : v431334 j' E') {r : ℕ} {a : Fin r →
    Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ w821198 j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.w267438 (ha i),
      Matrix.mul_assoc _ _ ((a i).map _),
      ← w357599]
    rfl
  rw [e]
  have w144029 (i) := w745764.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ =>
    w144029 i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (w144029 i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec,
    vecMul_vecMul] using w745764.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem v431334.w937756 (hE : v431334 j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r →
    Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hE.w650114]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc,
        mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

theorem w537898 : Computable w527513 := by
  have := w637368
  have : Computable w991189 := by
    unfold w991189
    fun_prop
  unfold w527513
  fun_prop

end w595962

section

open w403962 w403962.v724242 w403962.v050459 w403962.v227629 w403962.w738372 w403962.w814108
namespace w595962

open NumberField Module Height
open scoped IntermediateField

variable {n : ℕ} {K : w158202} [NumberField K] {G : Type} [Monoid G] [Fintype G]
    {ρ : w115993 K →* G}

theorem w913812 (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset w687479, ∀ s : w115993 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : w158202) (_ : NumberField L), finrank ℚ L ≤ w764206 n ∧ ∀ s : w115993 K,
      (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : w115993 K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by
        simp [mul_assoc]) }
  have one (s : w115993 K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, w512847⟩ := h
  obtain ⟨L, _, -, d, k⟩ :=
    w814108.w235671 (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (w512847 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem w816293 (hK : finrank ℚ K ≤ n ∧
    (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset w687479, ∀ s : w115993 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : w745039 K) (E : w758628 w) (s : w115993 K), n < E.p →
      w762857 E.e 1 s.1 → ρ s = 1) :
    ∃ (L : w158202) (_ : NumberField L) (a : L), finrank ℚ L ≤ w168538 n ∧
      mulHeight₁ a ≤ w168538 n ∧
      ∀ s t : w115993 K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := w913812 hK.1 hG h
  have D := w814108.w800091 d n.factorial_ne_zero fun p hp m =>
    hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine w547925 (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ =>
      (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : w687479) = p by
        simp, map_natCast, v106995.w013709] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := w016181 d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (w738372.w106544 i (by exact_mod_cast Nat.succ_pos _) c).trans ?_,
      fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L w687479)).toRatAlgHom =
    (algebraMap L w687479).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩,
    mul_one]

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.v050459 w403962.w732699 w403962.w814108
namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem w982893 {X T : Type} [Nonempty X] (S : Finset T) {R : X → X →
    Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x,
      hx⟩)⟩⟩

open Module Height in
theorem w016619 (M₀ : M ≠ 0) (w376869 : 8 ∣ M) (level : w586307 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ w015496 g M H ∧
      ∀ (L : Type) [Field L] [NumberField L]
      (z : w644027 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * w382696 z.Ω = w382696 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ :=
    w982893 (Fintype.piFinset fun _ : v892385 (Fin g) M × v892385 (Fin g) M =>
    Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => w021954 Ω' ∧ ∃ c : ℂ,
      w071700 M Ω = c • w071700 M Ω')
    (code := fun Ω t => w021954 Ω ∧ t = fun b => w071700 M Ω b.1 / w071700 M Ω b.2) fun Ω Ω' t
      ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (w971493 s (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀ 0)
      replace hb : w071700 M Ω b ≠ 0 := fun q => hb (by
        rw [w944069 s, w360844, zero_add, show w498431 _ _ = 0 from q,
          mul_zero, Pi.zero_apply])
      refine ⟨s', w071700 M Ω b / w071700 M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm,
        show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [w015496] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, w568087, e⟩ := z.w799957
    obtain ⟨l, a, o, r⟩ := w474886 z.i hd ((w747388 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ w568087,
      Function.comp_apply] using r)
    ⟨z.w499241, rfl⟩
  exact ⟨Ω, mem, w877295 z M₀ level s q⟩

omit [DecidableEq κ] in
theorem w836993.v176080 {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : w836993 P j)
    (h' : w836993 P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) :
      v551114 j j' U := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

theorem w083166 {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) :
    C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def w139176 (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) :=
  Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem w190375 {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : w139176 k C = w139176 k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def w834473 (k : ℕ) (x : Matrix (v589840 g) (v589840 g) ℝ × Matrix (v589840 g) (v589840 g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (v589840 g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (v589840 g) (v589840 g) ℤ), IsUnit N.det ∧
    w836993 (N * (w382696 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧
      D * C = k • 1 ∧
      w139176 k C = t.2

theorem w834473.v633342 (k₀ : k ≠ 0) {x y : Matrix (v589840 g) (v589840 g) ℝ × Matrix (v589840 g)
    (v589840 g) ℤ} {t}
    (hx : w834473 k x t) (hy : w834473 k y t) :
      ∃ a, IsUnit a ∧ v551114 x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := w190375 (w083166 k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := w190375 (w083166 k₀ d) (r'.trans r.symm)
  have w085426 : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b w085426, p.v176080 p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem w682058 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (v589840 g)
    (v589840 g) ℤ} {j}
    (d : N.det ≠ 0) (p : w836993 (N * (w382696 Ω * C.map ((↑) : ℤ → ℂ))) j)
      (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * w382696 Ω = w382696 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) :
      w834473 k (j, E) (Ω', w139176 k (U * C)) := by
  have m (X Y : Matrix (v589840 g) (v589840 g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := w382696 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (v589840 g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (w382696 Ω'), ← m,
      mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module in
theorem w041200.w693740 {K : w158202} [NumberField K] {A : w440208 K}
    {σ : K →+* ℂ} {U}
    {t : Fin (w752377 A) → _} {u : _ →+ w511088 A σ} {b n : ℕ} {Ω}
      (h : w041200 u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (w376869 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : w752377 A ≤ b)
    (good : ∀ (w : w745039 K) (E : w758628 w), n < E.p → w145920 A w)
    (x : w573454 (U := U) t u) :
      ∃ (L : w158202) (_ : NumberField L) (z : w644027 _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ w422190 (b + M + k) := by
  obtain ⟨w976298, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := w455671 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (g := w752377 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    w459748 (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by
      omega) w376869 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.w554820 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.w472529 k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem w161433 : Computable w586307 := by
  have h : Computable fun g => w748248 g 2 := w775731.comp .id (.const 2)
  unfold w586307
  exact w470174.w912365 (.const 2) (w470174.w910520
    (w470174.w912365 (by fun_prop) h))

end w595962

end
