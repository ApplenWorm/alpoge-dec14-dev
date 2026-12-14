import Mathlib
import P.M55075
import P.M58891
import P.M95921
import P.M21854
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M

namespace w697618

open MvPolynomial w733392 w733392.E

section w943908

variable {σ τ R : Type*} [CommRing R]

theorem w404248 {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem w032075 (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem w664444 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem w208890 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem w683508 {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem w648616 {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem w631318 {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem v608009 (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem w502107 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem w828539 : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem w234740 : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end w943908

theorem w694758 (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [w367814.w505619]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact w234740.trans (by norm_num)
  · exact w234740.trans (by norm_num)
  · exact (w208890 (w631318 2 (v608009 _)) (v608009 _)).trans (by norm_num)
  · exact (w683508 (w502107 _) (w208890 (w683508 (v608009 _) (v608009 _)) (v608009 _))).trans (by norm_num)
  · exact (w683508 (w502107 _) (w208890 (w683508 (v608009 _) (v608009 _)) (w631318 2 (v608009 _)))).trans (by norm_num)

theorem w672852 (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [w367814.w917688]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact w234740.trans (by norm_num)
  · exact w234740.trans (by norm_num)
  · exact (w683508 (w502107 _) (v608009 _)).trans (by norm_num)
  · exact (w683508 (w502107 _) (v608009 _)).trans (by norm_num)
  · exact (w683508 (w502107 _) (v608009 _)).trans (by norm_num)

theorem w491043 (i : Fin 5) : (w511031 ℤ (X i)).totalDegree ≤ 2 := by
  rw [w367814.w452125]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact w234740.trans (by norm_num)
  · exact w234740.trans (by norm_num)
  · exact w828539.trans (by norm_num)
  · exact w234740.trans (by norm_num)
  · exact w234740.trans (by norm_num)

theorem w325718 (m i : Fin 3) : (w374157 ℤ m i).totalDegree ≤ 2 := by
  simp only [w374157, Matrix.of_apply]
  fin_cases m
  · exact w694758 _
  · exact w672852 _
  · exact w491043 _

theorem w777802 {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (w208890 (w683508 (h _ _) (h _ _)) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w664444 (w648616 (w683508 (h _ _) (h _ _))) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w208890 (w683508 (h _ _) (h _ _)) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w664444 (w648616 (w683508 (h _ _) (h _ _))) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w208890 (w683508 (h _ _) (h _ _)) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w664444 (w648616 (w683508 (h _ _) (h _ _))) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w208890 (w683508 (h _ _) (h _ _)) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w664444 (w648616 (w683508 (h _ _) (h _ _))) (w683508 (h _ _) (h _ _))).trans (max_self _).le
  · exact (w208890 (w683508 (h _ _) (h _ _)) (w683508 (h _ _) (h _ _))).trans (max_self _).le

theorem w890102 (m i : Fin 3) : ((w374157 ℤ).adjugate m i).totalDegree ≤ 4 :=
  w777802 (w374157 ℤ) 2 w325718 m i

theorem w316532 (i : Fin 5) : (D ℤ (X i : w550267 ℤ)).totalDegree ≤ 3 :=
  (w733392.G.w713855.w000312 (X i)).trans (by have := v608009 (R := ℤ) i; omega)

theorem w840584 : (v601280 ℤ).totalDegree ≤ 3 :=
  (w208890 (w631318 3 (v608009 (R := ℤ) (3 : Fin 5))) (w631318 2 (v608009 (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem v113546 {w871030 : Type*} [Field w871030] [CharZero w871030] (d : Derivation ℚ w871030 w871030) {n : ℕ}
    (η : Fin n → w871030) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end w697618

end w733392.M

namespace w733392.M

namespace w697618

open MvPolynomial w733392 w733392.E

theorem w416890 {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    w224396 d y n ↔ Matrix.vecMul n ((w374157 ℤ).map (aeval y)) =
      fun i => d (y (w645909 i)) - d (y 0) * aeval y (D ℤ (X (w645909 i))) := by
  simp only [w224396, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, w374157, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem w126723 (K : Type*) [Field K] (y : Fin 5 → K) :
    ((w374157 ℤ).map (aeval y)).det = 24 * aeval y (v601280 ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (w374157 ℤ)
  rw [w473179 ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end w697618

open MvPolynomial w733392 w733392.E

theorem w461500 : w102489 := by
  intro K _ _ d y hy
  classical
  set A := (w374157 ℤ).map (aeval y) with hA
  have w557112 : IsUnit A.det := by
    rw [hA, w697618.w126723]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (w645909 i)) - d (y 0) * aeval y (D ℤ (X (w645909 i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show w224396 d y (Matrix.vecMul r A⁻¹)
    rw [w697618.w416890, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ w557112,
      Matrix.vecMul_one]
  · intro n hn
    change w224396 d y n at hn
    rw [w697618.w416890, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ w557112, Matrix.vecMul_one]

namespace w697618

theorem v537254 {w871030 : Type*} [Field w871030] [CharZero w871030] (d : Derivation ℚ w871030 w871030) (η : Fin 10 → w871030)
    (Δ : w871030) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (w382075 : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (w750152 : aeval (fun i => aeval η (L i)) (v601280 ℤ) ≠ 0) (n : Fin 3 → w871030)
    (hn : w224396 d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (v601280 ℤ)) := by
  classical
  set y : Fin 5 → w871030 := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have w767865 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, v113546, Finset.mul_sum, ← w382075]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have w664327 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (w683508 ((w404248 _ _).trans ?_) (hG j))
    exact (w733392.E.w062303.w585398 j P).trans (Nat.sub_le _ _)
  have w000881 : ∀ Q : w550267 ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (w374157 ℤ).map (aeval y) with hA
  have w619250 := (w416890 d y n).1 hn
  rw [← hA] at w619250
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [w619250, hA, w126723] at key
  have hadj : ((w374157 ℤ).map (aeval y)).adjugate = (w374157 ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (w374157 ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (w645909 i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (w645909 i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((w374157 ℤ).adjugate i k)), ?_, ?_⟩
  · refine (w683508 (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (w683508 (w208890 (w664327 _) (w683508 (w664327 _) ((w404248 _ _).trans
      ((w032075 L hL _).trans (w316532 _))))) ((w404248 _ _).trans
      ((w032075 L hL _).trans (w890102 _ _)))).trans ?_
    have h1 := hL (w645909 i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ w750152)]
    simp only [map_mul, map_sum, map_sub, aeval_C, w767865, ← w000881]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (w645909 x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (w645909 x)))) * aeval y ((w374157 ℤ).adjugate x k) =
        Δ * (24 * aeval y (v601280 ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end w697618

theorem w957504 (w911673 : w733392.E.w859153) : w961068 := by
  intro F _ _ x z δ ξ lam mu m w871030 _ _ η d i hδ hS hG hu hi hD
  have w075152 := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [w916375] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := w911673 F w871030 z δ ξ m η d i (by omega) w075152 hG hΔ hi hD
  choose G w779249 w415612 using hE
  have w680930 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (v601280 ℤ))).totalDegree ≤ 3 := fun L hL =>
    (w697618.w404248 _ _).trans ((w697618.w032075 L hL _).trans w697618.w840584)
  have w946270 : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have w549564 : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, w624311⟩ := w697618.v537254 d η _ hΔ G (10 * δ) w779249 w415612 _ w946270 hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (v601280 ℤ)), ?_, ?_⟩
    · exact (w697618.w683508 hN (w680930 _ w549564)).trans (by omega)
    · have e1 : w140923 lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : w656543 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [w624311, pow_one, w916375, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, w624311⟩ := w697618.v537254 d η _ hΔ G (10 * δ) w779249 w415612 _ w549564 hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (v601280 ℤ)), ?_, ?_⟩
    · exact (w697618.w683508 hN (w680930 _ w946270)).trans (by omega)
    · have e1 : w140923 lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : w656543 lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [w624311, pow_one, w916375, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end w733392.M
