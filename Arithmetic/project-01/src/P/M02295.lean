import Mathlib
import P.M49818
import P.M72770
import P.M10597

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w479360

open MvPolynomial w733392.G w733392.E

noncomputable section

abbrev w299855 : Type := MvPolynomial (Fin 10) ℚ

abbrev w693447 : w028937 →+* w299855 := map (Int.castRingHom ℚ)

theorem v682651 : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem w230366 : Function.Injective w693447 := map_injective _ v682651

theorem w514888 (p : w028937) : (w693447 p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ v682651]

theorem w079925 (p : w028937) : (w693447 p).vars = p.vars := vars_map_of_injective _ v682651

theorem w836777 {w : Fin 10} {N : w028937} (h : w813283 w N) : w813283 w (w693447 N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [w079925]; exact h.1.1
  · rw [w514888, coeff_map]; exact fun h' => h.1.2 (v682651 (by simpa using h'))
  · rw [w514888]; exact h.2

theorem w420627 (p q : w299855) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem w709757 (w : Fin 10) (N R d : w299855) (hN : w813283 w N) (hR : R ≠ 0)
    (w666257 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have w595136 : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact w595136 he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact w595136 he
  have w029106 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have w914978 : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (w666257 m hm).le)
  have w959680 : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd w029106] at w914978; omega
  have w226332 : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have w795580 := totalDegree_mul_of_isDomain hd he0
  rw [← he] at w795580
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, w959680, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have w579870 : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at w579870
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at w579870; exact hd w579870
  rw [w579870]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem w936166 (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (w314287 w277002 : w028937) (hN : w813283 w w314287)
    (hc : w896623 z w314287 w277002) : IsRelPrime (w693447 w314287) (w693447 w277002) := by
  obtain ⟨A, B, -, -, w713276, w573381⟩ := hc
  intro d h1 h2
  refine w709757 w (w693447 w314287) (w693447 (A * w314287 + B * w277002)) d (w836777 hN) ?_ ?_ h1 ?_
  · exact fun h => w713276 (w230366 (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ v682651] at hm
    by_contra hmw
    have hw : w ∈ (A * w314287 + B * w277002).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := w573381 hw
    simp [w515026] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def v034202 (w : Fin 10) : w299855 →ₐ[ℚ] w299855 := bind₁ (fun i => if i ≤ w then (X i : w299855) else 0)

theorem w495580 (w : Fin 10) (p : w299855) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : v034202 w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (v034202 w).toRingHom) (f₂ := RingHom.id w299855)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [v034202]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [v034202, this]

theorem w561756 (w : Fin 10) (p : w299855) : v034202 w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : w299855) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with w462557
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact w462557
  · simp at hj

theorem w241316 (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem w492937 (w602979 : w711892) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (w314287 w277002 : w028937) (hN : w813283 w w314287)
    (w070265 : w314287.totalDegree ≤ δ ^ 14) (hbs : w693447 w277002 ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (w700477 : w277002.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (w693447 w314287) (w693447 w277002)) :
    ∃ α β P : w299855, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * w693447 w314287 + β * w693447 w277002 := by
  classical
  obtain ⟨w188591, w128625⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, w314287.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ w128625
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have w350689 : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w038161 : w.val ≤ 9 := by have := w.isLt; omega
  have w679712 : w693447 w314287 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, w079925]; intro i hi
    have := w188591.1 (Finset.mem_coe.mp hi); simpa [v746011] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have w775877 : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → w299855 := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have w588167 : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → w299855 := fun ι => M ι.2 * w693447 w277002 ^ (ι.1 : ℕ)
  have w063150 : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := w588167 ι.2
    have h2 : (w693447 w277002 ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [w514888]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) w700477).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial w299855 := fun j => Polynomial.C (if j = w then w693447 w314287 else X j)
  have w687556 : ∀ j : Fin 10, w.val ≤ j.val → w813283 j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with w462557
    · subst w462557; exact w836777 ⟨w188591, w128625⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [v746011]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have w842001 : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ w534134 (n := 10) w.val := by simp [w534134]
  have w728137 : ∏ j ∈ w534134 (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, w514888, hD]
    · intro j _ w462557; simp [Rel, w462557, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have w725415 : 1 * (∏ j ∈ w534134 (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [w728137, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) w038161)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, w961853, A, -, hA⟩ := w602979 10 w.val 1 0 (11 * a) Rel I Ψ w687556 w842001 w063150 w725415
  have w671926 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at w671926
  have w961691 : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (w241316 w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = v034202 w ((A w).coeff 0) * w693447 w314287 := by
    have h1 := congrArg (v034202 w) (sub_eq_zero.mp w671926)
    rw [w495580 w _ w961691, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [w495580 w _ w679712]
    · intro j hj w462557
      have hj' : ¬ j ≤ w := by
        intro hle; apply w462557; simp [w534134] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [w462557, v034202, hj']
    · intro h; exact absurd hwu h
  let w704041 : Polynomial w299855 := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have w129612 : w704041.eval (w693447 w277002) = ∑ ι, v ι • Ψ ι := by
    simp only [w704041, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have w594669 : ∀ j, w704041.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [w704041, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have w905915 : ∀ j, w704041.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [w594669]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have w061331 : ∀ j, (w704041.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [w594669]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (w588167 _)
    · simp
  have w435153 : w704041 ≠ 0 := by
    obtain ⟨w994948, w886568⟩ := Function.ne_iff.mp w961853
    intro hP
    have h1 : (w704041.coeff (w994948.1 : ℕ)).coeff (e w994948.2) = v w994948 := by
      rw [w594669, coeff_sum, Finset.sum_eq_single w994948]
      · simp [M, coeff_monomial]
      · intro ι _ w713276
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro w441559; exact w713276 (Prod.ext (Fin.ext h) (w775877 w441559))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact w886568 h1.symm
  obtain ⟨Q, hQ, w216735⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd w704041 w435153 0
  simp only [map_zero, sub_zero] at hQ w216735
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 w704041 = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have w894379 : ∀ j, Q.coeff j = w704041.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => w216735 (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [w894379]; exact w905915 _
  have w513159 : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [w894379]; exact w061331 _
  have hYE : Q.eval (w693447 w277002) = Q.divX.eval (w693447 w277002) * w693447 w277002 + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (w693447 w277002)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have w246507 : (∑ ι, v ι • Ψ ι) = w693447 w277002 ^ r * Q.eval (w693447 w277002) := by
    rw [← w129612, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have w406210 : w693447 w314287 ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [w514888, totalDegree_zero] at this; omega
  have w871032 : w693447 w277002 ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain w406210 hu0
    rw [hu', totalDegree_one, w514888] at this
    omega
  have hdvd : w693447 w314287 ∣ w693447 w277002 ^ r * Q.eval (w693447 w277002) := ⟨v034202 w ((A w).coeff 0), by rw [← w246507, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [w894379]; exact supported_mono (w241316 w) (w905915 _)
  have w502759 : Q.eval (w693447 w277002) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have w845739 : Q.divX.eval (w693447 w277002) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have w331650 : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : w693447 w314287 * v034202 w α0 = w693447 w314287 * α0 := by
      have := congrArg (v034202 w) hα0
      rw [map_mul, w495580 w _ w679712, w495580 w _ w502759] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ w406210 h1]; exact w561756 w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (w063150 ι))
  have w948063 : (Q.eval (w693447 w277002)).totalDegree ≤ 11 * a := by
    have := w420627 (w693447 w277002 ^ r) (Q.eval (w693447 w277002)) (pow_ne_zero _ w871032); rw [← w246507] at this; omega
  have w887083 : α0.totalDegree ≤ 11 * a := by
    have := w420627 (w693447 w314287) α0 w406210; rw [← hα0] at this; omega
  have w426862 : (Q.divX.eval (w693447 w277002)).totalDegree ≤ 11 * a := by
    have h1 := w420627 (w693447 w277002) (Q.divX.eval (w693447 w277002)) w871032
    have h2 : w693447 w277002 * Q.divX.eval (w693447 w277002) = Q.eval (w693447 w277002) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le w948063 (by omega)))
  have w352159 : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have w296089 : D ≤ δ ^ 14 := hD ▸ w070265
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ w296089)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (w693447 w277002), Q.coeff 0, hP0, hPs, w331650, neg_mem w845739, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def v821038 (f : w028937) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem w607135 (f : w028937) (m : Fin 10 →₀ ℕ) : v821038 f m = f.coeff m := rfl

theorem w745896 (f : w028937) : w316691 (v821038 f) = w061632 f := by
  classical
  unfold w316691 w061632
  have : (v821038 f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, w607135, mem_support_iff]
  rw [this]; rfl

theorem w270595 {T : Type} [Fintype T] (Φ : T → w028937) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, w061632 (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • w693447 (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, w961853, hvb, w036046⟩ := w733392.G.w381672 (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => v821038 (Φ (e i))) (e.symm t₀) (fun i => by rw [w745896]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : w299855 => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [w607135] using this⟩
  refine ⟨fun t => v (e.symm t), w961853, fun t => hvb _, ?_⟩
  ext x
  have := w036046 x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [w607135] using this

theorem w968663 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : w028937).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem w902661 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    w061632 (∑ m : s, monomial m.1 (g m) : w028937) ≤ s.card * B := by
  refine (w688363.w746574 _ _).trans ?_
  simp only [w688363.w594352]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem w717811 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : w028937).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem w354781 (p : w028937) (q : w299855) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem w807803 (p : w028937) (q : w299855) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, w759487⟩ := hi
  exact ⟨d, h hd, w759487⟩

theorem w797177 (p : w299855) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem w357666 (p : w299855) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem w317024 (α β P : w299855) (w314287 w277002 : w028937) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * w693447 w314287 + β * w693447 w277002) (hN : w061632 w314287 ≤ 2 ^ h) (hb : w061632 w277002 ≤ 2 ^ h) :
    ∃ αi βi Pi : w028937, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * w314287 + βi * w277002 ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        w061632 αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ w061632 βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        w061632 Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨w310890, hμ0⟩ := ne_zero_iff.mp hP0
  have w200870 : w310890 ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → w028937 := Sum.elim (fun m => monomial m.1 1 * w314287)
    (Sum.elim (fun m => monomial m.1 1 * w277002) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, w061632 (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (w688363.w311333 _ _).trans (by rw [w688363.w594352]; simpa using hN)
    · exact (w688363.w311333 _ _).trans (by rw [w688363.w594352]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, w688363.w594352]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : w299855) (f : w028937), ∑ m : p.support, p.coeff m.1 • w693447 (monomial m.1 1 * f) = p * w693447 f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, w357666]
  have w694113 : ∑ m : P.support, P.coeff m.1 • w693447 (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [w357666]
  have w881007 : ∑ t, c t • w693447 (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, w694113, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨w310890, w200870⟩)
  obtain ⟨d, w579870, hdb, w556196⟩ := w270595 Φ c t₀ h hΦ hμ0 w881007
  let αi : w028937 := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : w028937 := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : w028937 := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : w028937),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have w207706 : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : w028937) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have w767176 : Pi = αi * w314287 + βi * w277002 := by
    have := w556196
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, w207706] at this
    linear_combination -this
  have w623298 : Pi ≠ 0 := by
    intro h0
    have := w717811 P.support (fun m => d (Sum.inr (Sum.inr m))) w310890 w200870
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : w028937) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact w579870 this.symm
  refine ⟨αi, βi, Pi, w623298, w968663 _ _, w968663 _ _, w968663 _ _, w767176, ?_⟩
  intro n hn
  have w251034 : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have w159720 : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [w251034]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (w902661 _ _ _ fun m => w159720 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (w902661 _ _ _ fun m => w159720 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (w902661 _ _ _ fun m => w159720 _).trans (Nat.mul_le_mul_right _ (by omega))

theorem w078458 (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem w477464 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end w733392.X.w479360

namespace w733392.X

open MvPolynomial w733392.G w733392.E w733392.X.w479360

theorem w475434 (w602979 : w711892) : w441309 := by
  intro z δ w hz hδ w314287 w277002 hN w070265 w815254 hbv w700477 w872332 hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : w693447 w277002 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, w079925]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [w515026] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, w752513, w761064, w970509, w675720, w513159, hrel⟩ :=
    w492937 w602979 w δ hδ w314287 w277002 hN w070265 hbs w700477 (w936166 w z hz w314287 w277002 hN hc)
  obtain ⟨αi, βi, Pi, w623298, w228417, w996353, w993096, w767176, hnorm⟩ :=
    w317024 α β P w314287 w277002 (δ ^ 892) hP0 hrel (w477464 δ hδ _ w815254) w872332
  have c1 := w797177 α _ w970509
  have c2 := w797177 β _ w675720
  have w915672 := w797177 P _ w513159
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := w078458 δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have w619322 : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have w291978 : ∀ (p : w028937) (q : w299855), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ w515026 z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (w807803 p q hpq hi))
    have := Fin.le_def.mp this
    simp [w515026]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← w767176]
  refine ⟨w291978 αi α w228417 w752513, w291978 βi β w996353 w761064, w623298, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (w807803 Pi P w993096 hi))
    have := Fin.lt_def.mp this
    simp [w515026]; omega
  · exact (w354781 αi α w228417).trans (w970509.trans w619322)
  · exact (w354781 βi β w996353).trans (w675720.trans w619322)
  · exact (w354781 Pi P w993096).trans (w513159.trans w619322)

end w733392.X
