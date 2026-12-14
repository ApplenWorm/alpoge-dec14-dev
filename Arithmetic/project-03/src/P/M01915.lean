module

public import P.M74485

@[expose] public section

noncomputable section

open w563048.V IntermediateField Polynomial
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
theorem w700820 {Q : v921748 k F} {y : F} {c : k}
    (hy : Q.1 (y - algebraMap k F c) = WithZero.exp (-1)) {p : k[X]} (hp : p ≠ 0) {e : ℕ}
    (he : Q.1 (aeval y p) ≤ WithZero.exp (-(e : ℤ))) : (X - C c) ^ e ∣ p := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  rw [← le_rootMultiplicity_iff hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hy1 : Q.1 y ≤ 1 := by
    rw [← sub_add_cancel y (algebraMap k F c)]
    exact Q.1.map_add_le (hy ▸ hlt.le) (w425345 Q c)
  have hqc : q.eval c ≠ 0 := fun h => hq (dvd_iff_isRoot.2 h)
  have w094685 : Q.1 (aeval y q) = 1 := by
    obtain ⟨r, hr⟩ : X - C c ∣ q - C (q.eval c) := dvd_iff_isRoot.2 (by simp)
    have e1 : aeval y q = algebraMap k F (q.eval c) + (y - algebraMap k F c) * aeval y r := by
      have := congrArg (aeval y) hr
      simp only [map_sub, map_mul, aeval_X, aeval_C] at this
      linear_combination this
    have hc1 : Q.1 (algebraMap k F (q.eval c)) = 1 := Q.2.2 _ hqc
    have hyr : Q.1 ((y - algebraMap k F c) * aeval y r) < 1 := by
      rw [map_mul, hy]
      exact mul_lt_one_of_lt_of_le hlt (w814209 Q hy1 r)
    rw [e1, Q.1.map_add_eq_of_lt_left (hc1.symm ▸ hyr), hc1]
  have w573381 : Q.1 (aeval y p) = WithZero.exp (-(rootMultiplicity c p : ℤ)) := by
    conv_lhs => rw [hpq]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hy, w094685, mul_one,
      ← WithZero.exp_nsmul]
    congr 1
    simp
  rw [w573381, WithZero.exp_le_exp] at he
  omega

omit [IsAlgClosed k] [w523590 k F] in
theorem w034211 (S : Finset (v921748 k F)) {y : F} {c : v921748 k F → k}
    (hc : Set.InjOn c S) (hy : ∀ Q ∈ S, Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
    (e : v921748 k F → ℕ) {p : k[X]} (hp : p ≠ 0)
    (he : ∀ Q ∈ S, Q.1 (aeval y p) ≤ WithZero.exp (-(e Q : ℤ))) :
    ∑ Q ∈ S, e Q ≤ p.natDegree := by
  have hd : ∏ Q ∈ S, (X - C (c Q)) ^ e Q ∣ p :=
    Finset.prod_dvd_of_coprime (fun Q hQ Q' hQ' w713276 =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id
        fun h => w713276 (hc hQ hQ' h)).pow)
      fun Q hQ => w700820 (hy Q hQ) hp (he Q hQ)
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _] at this
  simpa using this

omit [IsAlgClosed k] [w523590 k F] in
theorem w687178 (P : v921748 k F) {f : F} (hf : P.1 f < 1) :
    P.1 f ≤ WithZero.exp (-1) := by
  rcases eq_or_ne f 0 with rfl | w085608
  · simp
  have := (P.v456744 w085608).2 hf
  rw [P.w719894 w085608, WithZero.exp_le_exp]
  omega

theorem w289553 (b : v921748 k F) {w : F} (hw : b.v121985 w = 1) (N : ℕ) {a : F}
    (ha : b.1 a ≤ 1) : ∃ (p : k[X]) (a' : F), b.1 a' ≤ 1 ∧ a = aeval w p + w ^ N * a' := by
  induction N with
  | zero => exact ⟨0, a, ha, by simp⟩
  | succ N ih =>
    obtain ⟨p, a', ha', e⟩ := ih
    have w579066 : w ≠ 0 := fun h => by simp [h, v921748.v121985] at hw
    refine ⟨p + C (b.ev a') * X ^ N, (a' - algebraMap k F (b.ev a')) / w, ?_, ?_⟩
    · have h1 := w687178 b (b.w350113 ha')
      rw [map_div₀, b.w719894 w579066, hw]
      exact div_le_one_of_le₀ h1 zero_le
    · rw [e, map_add, map_mul, aeval_C, map_pow, aeval_X, pow_succ]
      field_simp
      ring

def w549716 (b : v921748 k F) (p : F[X]) : k[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (b.ev (p.coeff i)) * X ^ i

omit [IsAlgClosed k] [w523590 k F] in
theorem w360812 (b : v921748 k F) (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (w549716 b p).coeff i = b.ev (p.coeff i) := by
  simp only [w549716, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, show i < p.natDegree + 1 by omega, ite_true]

omit [IsAlgClosed k] [w523590 k F] in
theorem w924148 (b : v921748 k F) (p : F[X]) :
    (w549716 b p).natDegree ≤ p.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

section w995687

variable {x : F} [w523590 k k⟮x⟯]

theorem w122973 (Q : v921748 k F) {a : k⟮x⟯}
    (ha : ((w334683 x).v163401 Q).1 a < 1) :
    Q.1 (a : F) ≤ WithZero.exp (-(w334683 x).e Q) := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have h1 := (((w334683 x).v163401 Q).v456744 a0).2 ha
  have h2 := (w334683 x).w732177 Q a
  have he := (w334683 x).w126749 Q
  have w308026 : (w334683 x).φ a ≠ 0 := (_root_.map_ne_zero _).2 a0
  change Q.1 ((w334683 x).φ a) ≤ _
  rw [Q.w719894 w308026, WithZero.exp_le_exp, h2]
  nlinarith

theorem w591007 (Q : v921748 k F) {a : k⟮x⟯} (ha : ((w334683 x).v163401 Q).1 a ≤ 1) :
    Q.1 (a : F) ≤ 1 :=
  (((w334683 x).v109832 Q _).2 rfl a).2 ha

theorem w936416 (Q : v921748 k F) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((w334683 x).v163401 Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1) :
    Q.1 (aeval y p - aeval y (w549716 ((w334683 x).v163401 Q) p)) ≤
      WithZero.exp (-(w334683 x).e Q) := by
  set b := (w334683 x).v163401 Q
  have e : aeval y p - aeval y (w549716 b p) = ∑ i ∈ Finset.range (p.natDegree + 1),
      ((p.coeff i - algebraMap k k⟮x⟯ (b.ev (p.coeff i)) : k⟮x⟯) : F) * y ^ i := by
    rw [aeval_eq_sum_range, w549716, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, ← sub_mul, AddSubgroupClass.coe_sub]
    rfl
  rw [e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (w122973 Q (b.w350113 (hp i))) (pow_le_one' hy _)).trans_eq
    (mul_one _)

variable (b : v921748 k k⟮x⟯) {y : F} {c : v921748 k F → k}
  (hc : Set.InjOn c ((w334683 x).w467770 b).toFinset)
  (hy : ∀ Q, (w334683 x).v163401 Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

omit [w523590 k F] hc in
theorem w084446 (Q : v921748 k F) (hQ : (w334683 x).v163401 Q = b) : Q.1 y ≤ 1 := by
  rw [← sub_add_cancel y (algebraMap k F (c Q))]
  refine Q.1.map_add_le ?_ (w425345 Q _)
  rw [hy Q hQ, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem w435692 {p : k⟮x⟯[X]} (hp : ∀ i, b.1 (p.coeff i) ≤ 1)
    (hr : w549716 b p ≠ 0) (w573381 : ∀ Q, (w334683 x).v163401 Q = b →
      Q.1 (aeval y p) ≤ WithZero.exp (-(w334683 x).e Q)) :
    ((w334683 (k := k) x).v957260 : ℤ) ≤ p.natDegree := by
  set m := w334683 (k := k) x
  set S := (m.w467770 b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.v163401 Q = b := (m.w467770 b).mem_toFinset
  have key := w034211 S hc (fun Q hQ => hy Q (hS.1 hQ))
    (fun Q => (m.e Q).toNat) hr fun Q hQ => by
      have h1 := w573381 Q (hS.1 hQ)
      have h2 := w936416 Q (p := p) (by rw [hS.1 hQ]; exact hp)
        (w084446 b hy Q (hS.1 hQ))
      rw [hS.1 hQ] at h2
      rw [Int.toNat_of_nonneg (m.w126749 Q).le]
      have := Valuation.map_sub_le Q.1 h1 h2
      rwa [sub_sub_cancel] at this
  rw [← w679043 m b]
  have h3 := w924148 b p
  calc ∑ Q ∈ S, m.e Q = ((∑ Q ∈ S, (m.e Q).toNat : ℕ) : ℤ) := by
        push_cast
        exact Finset.sum_congr rfl fun Q _ => (Int.toNat_of_nonneg (m.w126749 Q).le).symm
    _ ≤ p.natDegree := by exact_mod_cast key.trans h3

theorem w056376 {p : k⟮x⟯[X]}
    (w795580 : (p.natDegree : ℤ) < (w334683 (k := k) x).v957260)
    (w573381 : ∀ Q, (w334683 x).v163401 Q = b → Q.1 (aeval y p) ≤ 1) (i : ℕ) :
    b.1 (p.coeff i) ≤ 1 := by
  by_contra hi
  push Not at hi
  obtain ⟨j, w693883, hj⟩ := (Finset.range (p.natDegree + 1)).exists_max_image
    (fun i => b.1 (p.coeff i)) ⟨0, by simp⟩
  have hmax : ∀ i, b.1 (p.coeff i) ≤ b.1 (p.coeff j) := fun i => by
    by_cases h : i ≤ p.natDegree
    · exact hj i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_le
  set a := p.coeff j
  have w350689 : 1 < b.1 a := hi.trans_le (hmax i)
  have a0 : a ≠ 0 := fun h => by
    rw [h, map_zero] at w350689
    exact not_lt_of_ge zero_le w350689
  set p' := C a⁻¹ * p
  have hp' : ∀ i, b.1 (p'.coeff i) ≤ 1 := fun i => by
    rw [coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax i) zero_le
  have w237745 : p'.natDegree = p.natDegree := natDegree_C_mul (inv_ne_zero a0)
  have hr : w549716 b p' ≠ 0 := by
    intro h
    have := w360812 b p' (i := j) (by rw [w237745]; simp at w693883; omega)
    rw [h, coeff_zero, coeff_C_mul, inv_mul_cancel₀ a0, b.w362701 (a := 1) (by simp)] at this
    exact zero_ne_one this
  have hv' : ∀ Q, (w334683 x).v163401 Q = b →
      Q.1 (aeval y p') ≤ WithZero.exp (-(w334683 x).e Q) := fun Q hQ => by
    have hlt : ((w334683 x).v163401 Q).1 a⁻¹ < 1 := by
      rw [hQ, map_inv₀]
      exact inv_lt_one_of_one_lt₀ w350689
    rw [map_mul, aeval_C, map_mul]
    exact (mul_le_mul' (w122973 Q hlt) (w573381 Q hQ)).trans_eq (mul_one _)
  have := w435692 b hc hy hp' hr hv'
  rw [w237745] at this
  omega

end w995687

section Generator

variable {x : F} [w523590 k k⟮x⟯] (b : v921748 k k⟮x⟯) {y : F} {c : v921748 k F → k}
  (hc : Set.InjOn c ((w334683 x).w467770 b).toFinset)
  (hy : ∀ Q, (w334683 x).v163401 Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1))
include hc hy

theorem w567428 :
    (∀ i, b.1 ((minpoly k⟮x⟯ y).coeff i) ≤ 1) ∧
      ((minpoly k⟮x⟯ y).natDegree : ℤ) = (w334683 (k := k) x).v957260 := by
  set m := w334683 (k := k) x
  have : FiniteDimensional k⟮x⟯ F := w481568 m
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  have w723505 : G.Monic := minpoly.monic hyi
  have w579870 : 0 < G.natDegree := minpoly.natDegree_pos hyi
  have w484462 : (G.natDegree : ℤ) ≤ m.v957260 := by
    have h1 : G.natDegree ≤ Module.finrank k⟮x⟯ F := minpoly.natDegree_le y
    have h2 : Module.finrank k⟮x⟯ F = m.v957260 := w516317 m
    omega
  have hp0 : (X ^ G.natDegree - G).natDegree < G.natDegree := by
    rcases eq_or_ne (X ^ G.natDegree - G) 0 with h | h
    · rw [h, natDegree_zero]
      exact w579870
    · rw [natDegree_lt_iff_degree_lt h]
      calc (X ^ G.natDegree - G).degree < (X ^ G.natDegree : k⟮x⟯[X]).degree :=
            degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree w723505.ne_zero])
              (pow_ne_zero _ X_ne_zero) (by rw [leadingCoeff_X_pow, w723505.leadingCoeff])
        _ = G.natDegree := degree_X_pow _
  have hc0 := w056376 b hc hy (p := X ^ G.natDegree - G)
    (lt_of_lt_of_le (by exact_mod_cast hp0) w484462)
    fun Q hQ => by
      rw [map_sub, minpoly.aeval, sub_zero, map_pow, aeval_X, map_pow]
      exact pow_le_one' (w084446 b hy Q hQ) _
  have hG : ∀ i, b.1 (G.coeff i) ≤ 1 := fun i => by
    have e : G.coeff i = (X ^ G.natDegree : k⟮x⟯[X]).coeff i - (X ^ G.natDegree - G).coeff i := by
      rw [coeff_sub]
      ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ (hc0 i)
    rw [coeff_X_pow]
    split_ifs <;> simp
  refine ⟨hG, le_antisymm w484462 (w435692 b hc hy hG ?_ fun Q _ => ?_)⟩
  · intro h
    have := w360812 b G (i := G.natDegree) le_rfl
    rw [h, coeff_zero, w723505.coeff_natDegree, b.w362701 (a := 1) (by simp)] at this
    exact zero_ne_one this
  · rw [minpoly.aeval, map_zero]
    exact zero_le

theorem w573296 : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have : FiniteDimensional k⟮x⟯ F := w481568 (w334683 (k := k) x)
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  have h1 : k⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [IntermediateField.adjoin.finrank hyi, IntermediateField.finrank_top']
    have := (w567428 b hc hy).2
    have h2 : Module.finrank k⟮x⟯ F = (w334683 (k := k) x).v957260 :=
      w516317 (w334683 (k := k) x)
    omega)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hyi.isAlgebraic, h1]
  rfl

end Generator

section Derivative

variable {x : F} [w523590 k k⟮x⟯]

theorem w547328 {w : k⟮x⟯} (w631577 : w903725 k (w : F)) (Q : v921748 k F)
    (hb : ((w334683 x).v163401 Q).v121985 w = 1) {a : k⟮x⟯}
    (ha : ((w334683 x).v163401 Q).1 a ≤ 1) :
    Q.1 (w093574 k Q.u (a : F)) ≤ Q.1 (w093574 k Q.u (w : F)) := by
  set δ := w093574 k Q.u
  set b := (w334683 x).v163401 Q
  have w252856 : δ (w : F) ≠ 0 := (w646193 (w847504 Q)).1 w631577
  obtain ⟨p, a', ha', e⟩ := w289553 b hb (Q.v121985 (δ (w : F))).toNat ha
  set N := (Q.v121985 (δ (w : F))).toNat
  have hcoe : (a : F) = aeval (w : F) p + (w : F) ^ N * (a' : F) := by
    have := congrArg (IntermediateField.val k⟮x⟯) e
    rwa [map_add, map_mul, map_pow, ← aeval_algHom_apply] at this
  have hreg : Q.1 (a' : F) ≤ 1 := w591007 Q ha'
  have w579066 : w ≠ 0 := fun h => by simp [h, v921748.v121985] at hb
  have hw1 : Q.1 (w : F) ≤ WithZero.exp (-1) :=
    (w122973 Q ((b.v456744 w579066).1 (by omega))).trans
      (WithZero.exp_le_exp.2 (by have := (w334683 x).w126749 Q; omega))
  have w121965 : Q.1 (w : F) ≤ 1 :=
    hw1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have w627839 : Q.1 ((w : F) ^ N) ≤ Q.1 (δ (w : F)) := by
    rw [map_pow, Q.w719894 w252856]
    calc Q.1 (w : F) ^ N ≤ WithZero.exp (-1) ^ N := pow_le_pow_left₀ zero_le hw1 N
      _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
      _ ≤ WithZero.exp (-Q.v121985 (δ (w : F))) :=
        WithZero.exp_le_exp.2 (by have := Int.self_le_toNat (Q.v121985 (δ (w : F))); omega)
  have hN : Q.1 (N : F) ≤ 1 := by
    rw [← map_natCast (algebraMap k F)]
    exact w425345 Q _
  rw [hcoe, map_add, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  refine Q.1.map_add_le ?_ (Q.1.map_add_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_mul' (w814209 Q w121965 _) le_rfl).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' w627839 (w182509 Q hreg)).trans_eq (mul_one _)
  · rw [map_mul, map_mul, map_mul, map_pow]
    calc _ ≤ 1 * (1 * (1 * Q.1 (δ (w : F)))) :=
          mul_le_mul' hreg (mul_le_mul' hN (mul_le_mul' (pow_le_one' w121965 _) le_rfl))
      _ = _ := by simp

omit [IsAlgClosed k] [w523590 k F] [w523590 k k⟮x⟯] in
theorem w722503 (δ : Derivation k F F) (p : k⟮x⟯[X]) (y : F) :
    δ (aeval y p) - aeval y (derivative p) * δ y =
      ∑ i ∈ Finset.range (p.natDegree + 1), y ^ i * δ ((p.coeff i : k⟮x⟯) : F) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum, derivative_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, map_mul (aeval y), map_mul (aeval y), aeval_C, aeval_C,
    map_pow (aeval y), aeval_X, Derivation.leibniz,
    Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply,
    map_pow, aeval_X]
  ring

theorem w113943 {w : k⟮x⟯} (w631577 : w903725 k (w : F)) (Q : v921748 k F)
    (hb : ((w334683 x).v163401 Q).v121985 w = 1) {p : k⟮x⟯[X]}
    (hp : ∀ i, ((w334683 x).v163401 Q).1 (p.coeff i) ≤ 1) {y : F} (hy : Q.1 y ≤ 1)
    (hpy : aeval y p = 0) :
    Q.1 (aeval y (derivative p) * w093574 k Q.u y) ≤ Q.1 (w093574 k Q.u (w : F)) := by
  have e := w722503 (w093574 k Q.u) p y
  rw [hpy, map_zero, zero_sub] at e
  rw [← Valuation.map_neg, e]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (pow_le_one' hy _) (w547328 w631577 Q hb (hp i))).trans_eq
    (one_mul _)

end Derivative

end w655421
