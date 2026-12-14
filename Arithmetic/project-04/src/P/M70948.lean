import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w916447

variable {K : Type} [Field K] [CharZero K]

theorem w713358 {σ : Type} (A : Subalgebra ℚ K) (w : σ → K) (hw : ∀ i, w i ∈ A)
    (q : MvPolynomial σ ℤ) : aeval w q ∈ A := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

def w078245 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => by rw [eq_ratCast]; exact hq q }

def w549670 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) (D : Derivation ℚ K K) :
    Subalgebra ℚ K where
  carrier := {a | a ∈ O ∧ D a ∈ O}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  algebraMap_mem' q := ⟨by rw [eq_ratCast]; exact hq q,
    by rw [Derivation.map_algebraMap]; exact zero_mem O⟩

theorem w290624 {O : ValuationSubring K} {hq : ∀ q : ℚ, (q : K) ∈ O} {D : Derivation ℚ K K}
    {x : K} : x ∈ w549670 O hq D ↔ x ∈ O ∧ D x ∈ O := Iff.rfl

theorem w092987 {O : ValuationSubring K} {x : K} (h : O.valuation x = 1) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

theorem w764678 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 h1)
  have := (O.valuation_le_one_iff _).2 h2
  rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hx)] at this

theorem w949843 {O : ValuationSubring K} {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (h : O.valuation (a * b) = 1) : O.valuation a = 1 := by
  obtain ⟨-, hi⟩ := w092987 h
  have hab : a * b ≠ 0 := by intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have w055743 : b ≠ 0 := right_ne_zero_of_mul hab
  refine w764678 ha0 ha ?_
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact mul_mem hb hi

theorem w310440 {O : ValuationSubring K} {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K)
    (hf : ∀ i, f i ∈ O) (h : O.valuation (∏ i, f i) = 1) (i : ι) : O.valuation (f i) = 1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at h
  exact w949843 (hf i) (prod_mem fun j _ => hf j) h

theorem w468202 {O : ValuationSubring K} (p : Polynomial K) (hc : ∀ k, p.coeff k ∈ O)
    (hl : O.valuation p.leadingCoeff = 1) {x : K} (hx : p.eval x = 0) : x ∈ O := by
  by_contra w538510
  have w573381 : 1 < O.valuation x := by
    rw [← not_le, O.valuation_le_one_iff]; exact w538510
  have htop : O.valuation (p.coeff p.natDegree * x ^ p.natDegree) =
      O.valuation x ^ p.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  have w713276 : O.valuation x ^ p.natDegree ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one w573381))
  have w800715 : O.valuation (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) <
      O.valuation x ^ p.natDegree := by
    apply Valuation.map_sum_lt _ w713276
    intro i hi
    rw [map_mul, map_pow]
    calc O.valuation (p.coeff i) * O.valuation x ^ i ≤ 1 * O.valuation x ^ i :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 (hc i)) _
      _ = O.valuation x ^ i := one_mul _
      _ < O.valuation x ^ p.natDegree := pow_lt_pow_right₀ w573381 (Finset.mem_range.1 hi)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hx
  have := Valuation.map_add_eq_of_lt_right O.valuation (w800715.trans_eq htop.symm)
  rw [hx, htop, map_zero] at this
  exact w713276 this.symm

theorem w814309 {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : w032380 O τ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) {x : K}
    (hx : Q.eval₂ (aeval τ).toRingHom x = 0)
    (hl : O.valuation (aeval τ Q.leadingCoeff) = 1) : x ∈ O := by
  have hA : ∀ q : MvPolynomial (Fin n) ℤ, aeval τ q ∈ O :=
    fun q => w713358 (w078245 O hO.1) τ (fun i => hO.2 i) q
  have w308160 : (aeval τ).toRingHom Q.leadingCoeff ≠ 0 := by
    intro h0; change aeval τ Q.leadingCoeff = 0 at h0
    rw [h0, map_zero] at hl; exact zero_ne_one hl
  refine w468202 (Q.map (aeval τ).toRingHom) (fun k => ?_) ?_ (by rwa [Polynomial.eval_map])
  · rw [Polynomial.coeff_map]; exact hA _
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ w308160]; exact hl

theorem w636377 {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : w032380 O τ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) {x : K} (hx0 : x ≠ 0)
    (hx : Q.eval₂ (aeval τ).toRingHom x = 0)
    (ht : O.valuation (aeval τ Q.trailingCoeff) = 1) : x⁻¹ ∈ O := by
  letI := invertibleOfNonzero hx0
  refine w814309 hO Q.reverse ?_ (by rwa [Polynomial.reverse_leadingCoeff])
  rw [← invOf_eq_inv]; exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ _).2 hx

theorem v830809 {n : ℕ} {O : ValuationSubring K} {τ : Fin n → K} (hO : w032380 O τ)
    {x : K} (hx : IsIntegral (ring τ) x) : x ∈ O := by
  obtain ⟨p, hm, hp⟩ := hx
  have hle : ring τ ≤ w078245 O hO.1 :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hO.2 i)
  refine w468202 (p.map (algebraMap (ring τ) K)) (fun k => ?_) ?_
    (by rwa [Polynomial.eval_map])
  · rw [Polynomial.coeff_map]; exact hle (p.coeff k).2
  · rw [(hm.map _).leadingCoeff, map_one]

theorem w667719 {n : ℕ} (τ : Fin n → K) (x : K) (R : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim x τ) R =
      (optionEquivLeft ℤ (Fin n) R).eval₂ (aeval τ).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem w424657 {n : ℕ} {O : ValuationSubring K} (D : Derivation ℚ K K) {τ : Fin n → K}
    (hA : ∀ q : MvPolynomial (Fin n) ℤ, D (aeval τ q) ∈ O) {θ : K} (hθ : θ ∈ O)
    (p : Polynomial (MvPolynomial (Fin n) ℤ)) :
    D (p.eval₂ (aeval τ).toRingHom θ) -
      (Polynomial.derivative p).eval₂ (aeval τ).toRingHom θ * D θ ∈ O := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun k a => ?_)
  · rw [Polynomial.eval₂_add, map_add, Polynomial.derivative_add, Polynomial.eval₂_add]
    convert add_mem hp hq using 1; ring
  · rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    convert mul_mem (pow_mem hθ k) (hA a) using 1
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring

theorem w968506 {σ : Type} {g g' : ℕ} (h : g ≤ g') {y : σ → K} {x : K}
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, hz⟩ := hx
  exact ⟨H, h0, (w951798 (Option σ) (Option σ) g g' H H).1 h hb, hz⟩

theorem rel {n g : ℕ} {τ : Fin n → K} {x : K} (hx : w854558 g τ x) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) ℤ), Q ≠ 0 ∧ Q.eval₂ (aeval τ).toRingHom x = 0 ∧
      v992012 g Q.leadingCoeff ∧ v992012 g Q.trailingCoeff := by
  obtain ⟨P, hP0, hPb, hPz⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w808703, -⟩ :=
    w951798 (Fin n) (Fin n) g g (0 : MvPolynomial (Fin n) ℤ) 0
  have hQ := w808703 P hPb
  refine ⟨optionEquivLeft ℤ (Fin n) P, ?_, ?_, hQ.2 _, hQ.2 _⟩
  · intro h; exact hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  · rw [← w667719]; exact hPz

theorem w475862 {n b : ℕ} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : w596923 b W) :
    v992012 (2 * (2 * b) + 1) ((optionEquivLeft ℤ (Fin n)).symm (Polynomial.derivative W)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w539633⟩ :=
    w951798 (Fin n) (Fin n) (2 * b) (2 * b) (0 : MvPolynomial (Fin n) ℤ) 0
  apply w539633
  rw [AlgEquiv.apply_symm_apply]
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (le_trans (Nat.sub_le _ _) hW.1 |>.trans
    (by omega)), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : W.coeff (k + 1) = 0
  · rw [hk, zero_mul]; exact (w951798 (Fin n) (Fin n) (2 * b) b 0 0).2.1
  have w453312 : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero hk).trans hW.1
  have hc : ((k : MvPolynomial (Fin n) ℤ) + 1) = C ((k : ℤ) + 1) := by simp
  obtain ⟨-, -, -, hC, -, -, hmul, -⟩ :=
    w951798 (Fin n) (Fin n) b b (W.coeff (k + 1)) (C ((k : ℤ) + 1))
  rw [hc, two_mul]
  refine hmul (hW.2 _) (hC _ ?_)
  have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.natAbs_natCast]
  exact w453312.trans Nat.lt_two_pow_self.le

end w916447

theorem w916447 : w985275 := by
  classical
  intro hC G G' hL hS w319278 g d X hy
  obtain ⟨w571516, w890316, -⟩ := hS
  have hG := hL.1
  have hind : AlgebraicIndependent ℚ X.τ := X.basis.1
  have hn : X.n ≤ d + 2 := by
    have := Fintype.card_le_of_injective X.T (Function.Injective.of_comp (f := X.y) hind.injective)
    simpa using this
  have w477261 : w678714 g X.τ := ⟨hind, hn.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩
  obtain ⟨θ, W, hgen, w703229, hθ⟩ := w319278 g X.K X.n X.τ w477261
  let E : w198150 := { K := X.K, τ := Fin X.n, y := X.τ, indep := hind }
  have hδ : ∀ a b, w854558 (G^[5] g) X.τ (X.y a - X.y b) := by
    intro a b
    have h1 := w571516 E g (X.y b) (X.y a) (hy.2 b) (hy.2 a)
    have h2 := w571516 E (G g) (X.y a) (-X.y b) (w916447.w968506
      (hG.w016201 1 g) (hy.2 a)) h1.2.2.1
    rw [sub_eq_add_neg]
    exact w916447.w968506 (hG.w324033 (i := 2) (by norm_num) le_rfl) h2.1
  set c := w492717 X.τ θ W.derivative with w839225
  set P : MvPolynomial (Option (Fin X.n)) ℤ :=
    (optionEquivLeft ℤ (Fin X.n)).symm (Polynomial.derivative W) with w799076
  have hPc : aeval (fun o : Option (Fin X.n) => o.elim θ X.τ) P = c := by
    rw [w916447.w667719, w799076, AlgEquiv.apply_symm_apply]; rfl
  have w232503 : 2 ≤ G^[1] g := le_trans (by omega) (hG.w188650 g)
  have h4 : 2 * (2 * G g) + 1 ≤ G^[4] g := by
    have a1 : 2 * G g ≤ G^[2] g := hG.v904578 w232503 le_rfl
    have a2 : 2 * (2 * G g) ≤ G^[3] g := hG.v904578 (hG.up w232503 (by norm_num)) a1
    exact hG.v707039 a2 (hG.up (le_trans (by norm_num) w232503) (by norm_num))
  have hPb : v992012 (G^[4] g) P :=
    (w951798 (Option (Fin X.n)) (Option (Fin X.n)) _ _ P P).1 h4
      (w916447.w475862 w703229)
  have hw : ∀ l, w854558 (G^[4] g) E.y ((fun o : Option (Fin X.n) => o.elim θ X.τ) l) := by
    intro l
    cases l with
    | none =>
      exact w916447.w968506 (hG.w324033 (i := 1) (by norm_num) le_rfl) hθ
    | some i =>
      exact w916447.w968506 (hG.w324033 (i := 2) (by norm_num) le_rfl)
        ((w571516 E (G g) θ θ hθ hθ).2.2.2.2.1 i)
  have hcs : w854558 (G^[5] g) X.τ c := by
    have h1 : v992012 (G^[4] g) (1 : MvPolynomial (Option (Fin X.n)) ℤ) := by
      have := (w951798 (Option (Fin X.n)) (Option (Fin X.n)) (G^[4] g) 0 P P).2.2.2.1 1
        (by simpa using Nat.one_le_two_pow)
      simpa using this
    have := (w890316 E (G^[4] g) (Option (Fin X.n))).1 _ c hw
      ⟨P, 1, hPb, h1, by simp, by rw [map_one, one_mul, hPc]⟩
    exact w916447.w968506 (le_of_eq (Function.iterate_succ_apply' G 4 g).symm) this
  let e : Option (Fin (d + 2) × Fin (d + 2)) → X.K :=
    fun o => o.elim c fun w085426 => X.y w085426.1 - X.y w085426.2
  have he : ∀ o, w854558 (G^[5] g) X.τ (e o) := by
    rintro (_ | ⟨a, b⟩)
    exacts [hcs, hδ a b]
  choose Q w307765 hQe hQl w717004 using fun o => w916447.rel (he o)
  refine ⟨∏ o, ((Q o).leadingCoeff * (Q o).trailingCoeff), ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun o _ => mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.2 (w307765 o))
      (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (w307765 o))
  · have hf : ∀ o ∈ (Finset.univ : Finset (Option (Fin (d + 2) × Fin (d + 2)))),
        v992012 (G^[5] g + G^[5] g) ((Q o).leadingCoeff * (Q o).trailingCoeff) := fun o _ =>
      (w951798 (Fin X.n) (Fin X.n) (G^[5] g) (G^[5] g) _ _).2.2.2.2.2.2.1 (hQl o) (w717004 o)
    have hp := ((w951798 (Fin X.n) (Option (Fin (d + 2) × Fin (d + 2))) (G^[5] g + G^[5] g) 0
      (0 : MvPolynomial (Fin X.n) ℤ) 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun o => (Q o).leadingCoeff * (Q o).trailingCoeff) hf).2
    refine (w951798 (Fin X.n) (Fin X.n) _ _ _ (0 : MvPolynomial (Fin X.n) ℤ)).1 ?_ hp
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have w623347 : d + 2 ≤ G^[5] g := hy.1.trans (hG.w016201 5 g)
    have w355749 : (d + 2) * (d + 2) ≤ G^[6] g := hG.v904578 w623347 w623347
    have w331617 : (d + 2) * (d + 2) + 1 ≤ G^[7] g :=
      hG.v707039 w355749 (hG.up (le_trans (by norm_num) w232503) (by norm_num))
    have w548892 : G^[5] g + G^[5] g ≤ G^[7] g := hG.up (hG.v707039 le_rfl le_rfl) (by norm_num)
    exact hL.le (hG.v904578 w331617 w548892) (by norm_num)
  intro O hO hH
  have hA : ∀ q : MvPolynomial (Fin X.n) ℤ, aeval X.τ q ∈ O :=
    fun q => w916447.w713358 (w916447.w078245 O hO.1) X.τ (fun i => hO.2 i) q
  rw [map_prod] at hH
  have hu := w916447.w310440 _ (fun o => hA _) hH
  have hunit : ∀ o, O.valuation (aeval X.τ (Q o).leadingCoeff) = 1 ∧
      O.valuation (aeval X.τ (Q o).trailingCoeff) = 1 := by
    intro o
    have h := hu o
    rw [map_mul] at h
    exact ⟨w916447.w949843 (hA _) (hA _) h,
      w916447.w949843 (hA _) (hA _) (by rwa [mul_comm] at h)⟩
  have hmem : ∀ o, e o ∈ O := fun o =>
    w916447.w814309 hO (Q o) (hQe o) (hunit o).1
  have hinv : ∀ o, e o ≠ 0 → (e o)⁻¹ ∈ O := fun o h0 =>
    w916447.w636377 hO (Q o) h0 (hQe o) (hunit o).2
  have w598112 : ∀ a, X.y a ∈ O := by
    intro a
    have := hmem (some (a, 0))
    simpa [e, X.zero] using this
  refine ⟨⟨⟨hO.1, w598112⟩, fun a b hab => ?_⟩, ?_⟩
  · have h0 : X.y a - X.y b ≠ 0 := sub_ne_zero.2 (X.injective.ne hab)
    exact w916447.w764678 h0 (hmem (some (a, b))) (hinv (some (a, b)) h0)
  have hc0 : c ≠ 0 := hgen.2.2.1
  have w515693 : c ∈ O := hmem none
  have hci : c⁻¹ ∈ O := hinv none hc0
  intro x hx j
  let A := w916447.w549670 O hO.1 (X.D j)
  have w336141 : ∀ i, X.τ i ∈ A := by
    intro i
    refine w916447.w290624.2 ⟨hO.2 i, ?_⟩
    have h := X.dual j i
    split_ifs at h
    · erw [h]; exact one_mem O
    · erw [h]; exact zero_mem O
  have w665042 : ∀ q : MvPolynomial (Fin X.n) ℤ, aeval X.τ q ∈ A :=
    fun q => w916447.w713358 A X.τ w336141 q
  have w736379 : θ ∈ O := w916447.w814309 hO W hgen.2.1 (by
    rw [hgen.1.leadingCoeff, map_one, map_one])
  have w197245 := w916447.w424657 (X.D j) (fun q => (w665042 q).2) w736379 W
  have w547309 : W.eval₂ (aeval X.τ).toRingHom θ = 0 := hgen.2.1
  rw [w547309, map_zero, zero_sub, neg_mem_iff] at w197245
  have w211035 : θ ∈ A := by
    refine w916447.w290624.2 ⟨w736379, ?_⟩
    have w764751 : c * X.D j θ ∈ O := w197245
    have := mul_mem hci w764751
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  have hadj : Algebra.adjoin ℚ (insert θ (Set.range X.τ)) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset w211035 (Set.range_subset_iff.2 w336141))
  have hcx := w916447.w290624.1 (hadj (hC X.K X.n X.τ θ W hind hgen x hx))
  have w970366 : c ∈ A := by
    rw [← hPc]
    refine w916447.w713358 A _ ?_ P
    rintro (_ | i)
    exacts [w211035, w336141 i]
  have w538510 : x ∈ O := w916447.v830809 hO hx
  have h2 := hcx.2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 : c * X.D j x ∈ O := by
    have := sub_mem h2 (mul_mem w538510 (w916447.w290624.1 w970366).2)
    rwa [add_sub_cancel_right] at this
  have := mul_mem hci h3
  rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this

end w439130.w705092.w374723
