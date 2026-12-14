import P.M20549

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D
open scoped WithZero

section Helpers

variable {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private lemma w438087 (v : w877358 Ω) (c : w340002) : v.1 (algebraMap w340002 Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (v.2.2 c hc).le

private lemma w034843 (v : w877358 Ω) {z : Ω} (hz : v.1 z ≤ 1) (q : w340002[X]) :
    v.1 (aeval z q) ≤ 1 := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using w438087 v a
  · rw [map_add]; exact v.1.map_add_le hp hq
  · rw [pow_succ, ← mul_assoc, map_mul, map_mul, aeval_X]
    exact mul_le_one' h hz

private lemma w301888 (q : w340002[X]) (e : w340002) (z : Ω) :
    ∃ q' : w340002[X], aeval z q - algebraMap w340002 Ω (q.eval e) =
        (z - algebraMap w340002 Ω e) * aeval z q' := by
  refine ⟨(q - C (q.eval e)) /ₘ (X - C e), ?_⟩
  have h := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr
      (show IsRoot (q - C (q.eval e)) e by simp))
  simp only [map_mul, map_sub, aeval_X, aeval_C] at h
  exact h.symm

private lemma w556980 (F : MvPolynomial (Fin 2) w340002) (x y : Ω) :
    MvPolynomial.aeval ![x, y] F = (w691968 F).eval₂ (aeval x).toRingHom y := by
  rw [w691968, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

private lemma w656480 (p : w340002[X]) (z : Ω) :
    aeval z p = algebraMap w340002 Ω p.leadingCoeff * (p.roots.map fun r =>
        z - algebraMap w340002 Ω r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := p) IsAlgClosed.card_roots_eq_natDegree]
  simp [map_multiset_prod, Multiset.map_map]

private lemma w544103 (P : w340002[X][X]) (e : w340002) (x y : Ω) :
    ∃ h ∈ Algebra.adjoin w340002 ({x, y} : Set Ω), P.eval₂ (aeval x).toRingHom y -
      aeval y (P.map (evalRingHom e)) = (x - algebraMap w340002 Ω e) * h := by
  choose q hq using fun j => w301888 (P.coeff j) e x
  have hx : x ∈ Algebra.adjoin w340002 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin w340002 ({x, y} : Set Ω) := Algebra.subset_adjoin (by simp)
  refine ⟨∑ j ∈ Finset.range (P.natDegree + 1), aeval x (q j) * y ^ j,
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ hy _), ?_⟩
  · rw [← Polynomial.aeval_subalgebra_coe (q j) _ ⟨x, hx⟩]; exact Subtype.property _
  · rw [aeval_def, eval₂_map, eval₂_eq_sum_range, eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
        coe_evalRingHom]
    rw [← sub_mul, hq j, mul_assoc]

private lemma w091761 {t : ℤᵐ⁰} (ht : t ≠ 0) (h1 : t ≤ 1) : ∃ n : ℕ, t =
    WithZero.exp (-(n : ℤ)) := by
  have hl : WithZero.log t ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ht]; simpa using h1
  exact ⟨(-WithZero.log t).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log ht]⟩

end Helpers

theorem w889310 {Ω : Type} [Field Ω] [Algebra w340002 Ω]
    (F : MvPolynomial (Fin 2) w340002) (x y : Ω)
    (e : w340002) (hgen : w340002⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0)
    (hlead : (w691968 F).leadingCoeff.eval e ≠ 0) (hsep : ((w691968 F).map (evalRingHom e)).Separable)
    (v : w877358 Ω) (w573381 : v.1 (x - algebraMap w340002 Ω e) < 1) :
    v.1 (x - algebraMap w340002 Ω e) = WithZero.exp (-1 : ℤ) := by
  classical
  set u := x - algebraMap w340002 Ω e with w428303
  set A := Algebra.adjoin w340002 ({x, y} : Set Ω) with w880115
  have hxA : x ∈ A := Algebra.subset_adjoin (by simp)
  have hyA : y ∈ A := Algebra.subset_adjoin (by simp)
  have w970366 : ∀ c : w340002, algebraMap w340002 Ω c ∈ A := fun c => Subalgebra.algebraMap_mem A c
  have hvc : ∀ c : w340002, c ≠ 0 → v.1 (algebraMap w340002 Ω c) = 1 := v.2.2
  have w606292 : ∀ c : w340002, v.1 (algebraMap w340002 Ω c) ≤ 1 := w438087 v
  have hvx : v.1 x ≤ 1 := by
    have : x = algebraMap w340002 Ω e + u := by rw [w428303]; ring
    rw [this]; exact v.1.map_add_le (w606292 e) w573381.le
  set P := w691968 F with hP
  have w644548 : P.eval₂ (aeval x).toRingHom y = 0 := by rw [← w556980]; exact hF
  have w639332 : ∀ j, v.1 (aeval x (P.coeff j)) ≤ 1 := fun j => w034843 v hvx _
  have w329734 : (P.coeff P.natDegree).eval e ≠ 0 := hlead
  have hlc : v.1 (aeval x (P.coeff P.natDegree)) = 1 := by
    obtain ⟨q, hq⟩ := w301888 (P.coeff P.natDegree) e x
    have h1 : aeval x (P.coeff P.natDegree) =
        algebraMap w340002 Ω ((P.coeff P.natDegree).eval e) + u * aeval x q := by
      rw [← hq]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left, hvc _ w329734]
    rw [hvc _ w329734, v.1.map_mul]
    exact (mul_le_of_le_one_right' (w034843 v hvx q)).trans_lt w573381
  have hvy : v.1 y ≤ 1 := by
    by_contra hy
    push Not at hy
    have hs := w644548
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hs
    have hlt : v.1 (∑ j ∈ Finset.range P.natDegree, aeval x (P.coeff j) * y ^ j) < v.1
        y ^ P.natDegree := by
      refine v.1.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy))) fun j hj => ?_
      rw [v.1.map_mul, v.1.map_pow]
      exact (mul_le_of_le_one_left' (w639332 j)).trans_lt
          (pow_lt_pow_right₀ hy (Finset.mem_range.mp hj))
    rw [hs, Valuation.map_neg, v.1.map_mul, v.1.map_pow, hlc, one_mul] at hlt
    exact lt_irrefl _ hlt
  have w287946 : ∀ z ∈ A, v.1 z ≤ 1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · rw [h]; exact hvx
      · rw [h]; exact hvy
    | algebraMap c => exact w606292 c
    | add a b _ _ ha hb => exact v.1.map_add_le ha hb
    | mul a b _ _ ha hb => rw [v.1.map_mul]; exact mul_le_one' ha hb

  set w214145 := P.map (evalRingHom e) with w254981
  have w262404 : w214145.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hsep.ne_zero
  obtain ⟨h, w147219, hh⟩ := w544103 P e x y
  rw [w644548, zero_sub] at hh
  have w831466 : aeval y w214145 = -(u * h) := by rw [← hh, neg_neg]
  have w322268 : v.1 (aeval y w214145) < 1 := by
    rw [w831466, Valuation.map_neg, v.1.map_mul]
    exact (mul_le_of_le_one_right' (w287946 h w147219)).trans_lt w573381
  have w882085 : ∀ r : w340002, v.1 (y - algebraMap w340002 Ω r) ≤ 1 := fun r => by
    rw [sub_eq_add_neg, ← map_neg]; exact v.1.map_add_le hvy (w606292 _)
  obtain ⟨y₀, hy₀, hvw⟩ : ∃ y₀ ∈ w214145.roots, v.1 (y - algebraMap w340002 Ω y₀) < 1 := by
    by_contra hno
    push Not at hno
    have hp : (w214145.roots.map fun r => v.1 (y - algebraMap w340002 Ω r)).prod = 1 :=
      Multiset.prod_eq_one fun a ha => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
        exact le_antisymm (w882085 r) (hno r hr)
    rw [w656480, v.1.map_mul, hvc _ w262404, one_mul, map_multiset_prod, Multiset.map_map]
        at w322268
    simp only [Function.comp_def] at w322268
    rw [hp] at w322268
    exact lt_irrefl _ w322268
  set w := y - algebraMap w340002 Ω y₀ with w032782
  set w544874 := algebraMap w340002 Ω w214145.leadingCoeff * ((w214145.roots.erase y₀).map fun r =>
      y - algebraMap w340002 Ω r).prod
    with w513159
  have w154703 : aeval y w214145 = w * w544874 := by
    rw [w656480, ← Multiset.cons_erase hy₀, Multiset.map_cons, Multiset.prod_cons,
        w513159, w032782]
    ring
  have w163147 : w544874 ∈ A := by
    refine A.mul_mem (w970366 _) (Subalgebra.multiset_prod_mem _ fun a ha => ?_)
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    exact A.sub_mem hyA (w970366 r)
  have w168138 : v.1 w544874 = 1 := by
    rw [w513159, v.1.map_mul, hvc _ w262404, one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    have w713276 : r ≠ y₀ := ((nodup_roots hsep).mem_erase_iff.mp hr).1
    have hyr : y - algebraMap w340002 Ω r = algebraMap w340002 Ω (y₀ - r) + w := by rw [w032782, map_sub]; ring
    simp only [Function.comp_apply]
    rw [hyr, Valuation.map_add_eq_of_lt_left, hvc _ (sub_ne_zero.mpr w713276.symm)]
    rwa [hvc _ (sub_ne_zero.mpr w713276.symm)]
  have w948701 : w544874 ≠ 0 := by intro h0; rw [h0, map_zero] at w168138; exact zero_ne_one w168138
  have w163423 : w * w544874 = -(u * h) := w154703.symm.trans w831466

  have w554030 : ∀ z ∈ A, ∃ c : w340002, ∃ a ∈ A, ∃ b ∈ A, z = algebraMap w340002 Ω c + u * a + w * b := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases (by simpa using hz : z = x ∨ z = y) with h | h
      · exact ⟨e, 1, A.one_mem, 0, A.zero_mem, by rw [h, w428303]; ring⟩
      · exact ⟨y₀, 0, A.zero_mem, 1, A.one_mem, by rw [h, w032782]; ring⟩
    | algebraMap c => exact ⟨c, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
    | add z z' _ _ ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', rfl⟩ := ih'
      exact ⟨c + c', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', by rw [map_add]; ring⟩
    | mul z z' _ hz' ih ih' =>
      obtain ⟨c, a, ha, b, hb, rfl⟩ := ih
      obtain ⟨c', a', ha', b', hb', w381982⟩ := ih'
      refine ⟨c * c', algebraMap w340002 Ω c * a' + a * z',
          A.add_mem (A.mul_mem (w970366 c) ha') (A.mul_mem ha hz'),
        algebraMap w340002 Ω c * b' + b * z', A.add_mem (A.mul_mem (w970366 c) hb') (A.mul_mem hb hz'), ?_⟩
      rw [w381982, map_mul]; ring
  have w424931 : ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → ∃ c : w340002, ∃ a' ∈ A, ∃ s' ∈ A, v.1 s' = 1 ∧
      a / s = algebraMap w340002 Ω c + u * (a' / s') := by
    intro a ha s hs hvs
    obtain ⟨c, a₁, ha₁, b₁, hb₁, w562902⟩ := w554030 a ha
    obtain ⟨d, a₂, ha₂, b₂, hb₂, hseq⟩ := w554030 s hs
    have hα : a * w544874 = algebraMap w340002 Ω c * w544874 + u * (a₁ * w544874 - h * b₁) := by
      rw [w562902]; linear_combination b₁ * w163423
    have hσ : s * w544874 = algebraMap w340002 Ω d * w544874 + u * (a₂ * w544874 - h * b₂) := by
      rw [hseq]; linear_combination b₂ * w163423
    have w492202 : a₂ * w544874 - h * b₂ ∈ A := A.sub_mem (A.mul_mem ha₂ w163147) (A.mul_mem w147219 hb₂)
    have w097204 : a₁ * w544874 - h * b₁ ∈ A := A.sub_mem (A.mul_mem ha₁ w163147) (A.mul_mem w147219 hb₁)
    have hs0 : s ≠ 0 := by intro h0; rw [h0, map_zero] at hvs; exact zero_ne_one hvs
    have hd : d ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, zero_add] at hσ
      have := congrArg v.1 hσ
      rw [Valuation.map_mul v.1 s w544874, hvs, w168138, one_mul, Valuation.map_mul] at this
      exact absurd this (ne_of_gt ((mul_le_of_le_one_right' (w287946 _ w492202)).trans_lt w573381))
    have hD0 : algebraMap w340002 Ω d ≠ 0 := (_root_.map_ne_zero _).mpr hd
    refine ⟨c / d, algebraMap w340002 Ω d * (a₁ * w544874 - h * b₁) - algebraMap w340002 Ω c * (a₂ * w544874 - h * b₂),
      A.sub_mem (A.mul_mem (w970366 d) w097204) (A.mul_mem (w970366 c) w492202), algebraMap w340002 Ω d * w544874 * s,
      A.mul_mem (A.mul_mem (w970366 d) w163147) hs, by
        rw [v.1.map_mul, v.1.map_mul, hvc d hd, w168138, hvs, one_mul, one_mul], ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination (algebraMap w340002 Ω d) * hα - (algebraMap w340002 Ω c) * hσ

  have w462571 : ∀ n : ℕ, ∀ a ∈ A, ∀ s ∈ A, v.1 s = 1 → a / s ≠ 0 → v.1 (a / s) =
      WithZero.exp (-(n : ℤ)) →
      ∃ k : ℕ, v.1 (a / s) = v.1 u ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a ha s hs hvs hz w483633
    obtain ⟨c, a', ha', s', hs', hvs', heq⟩ := w424931 a ha s hs hvs
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_add] at heq
      have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at heq; exact hz heq
      have hz' : a' / s' ≠ 0 := by rintro h0; rw [h0, mul_zero] at heq; exact hz heq
      have hle : v.1 (a' / s') ≤ 1 := by rw [v.1.map_div, hvs', div_one]; exact w287946 a' ha'
      obtain ⟨m, hm⟩ := w091761 ((Valuation.ne_zero_iff _).mpr hz') hle
      obtain ⟨mu, w952903⟩ := w091761 ((Valuation.ne_zero_iff _).mpr hu0) w573381.le
      have w365311 : mu ≠ 0 := by rintro rfl; rw [w952903] at w573381; simp at w573381
      have hn : (n : ℤ) = mu + m := by
        rw [heq, v.1.map_mul, w952903, hm, ← WithZero.exp_add, WithZero.exp_inj] at w483633
        omega
      obtain ⟨k, hk⟩ := ih m (by omega) a' ha' s' hs' hvs' hz' hm
      exact ⟨k + 1, by rw [heq, v.1.map_mul, hk, pow_succ, mul_comm]⟩
    · refine ⟨0, ?_⟩
      rw [heq, pow_zero, Valuation.map_add_eq_of_lt_left, hvc c hc]
      rw [hvc c hc, v.1.map_mul, v.1.map_div, hvs', div_one]
      exact (mul_le_of_le_one_right' (w287946 a' ha')).trans_lt w573381
  have w420389 : ∀ g ∈ A, g ≠ 0 → ∃ k : ℕ, v.1 g = v.1 u ^ k := by
    intro g hg hg0
    obtain ⟨n, hn⟩ := w091761 ((Valuation.ne_zero_iff _).mpr hg0) (w287946 g hg)
    simpa using w462571 n g hg 1 A.one_mem (by simp) (by simpa using hg0) (by simpa using hn)
  obtain ⟨π, hπ⟩ := v.2.1 (WithZero.exp (-1 : ℤ))
  have w113218 : π ∈ w340002⟮x, y⟯ := hgen ▸ IntermediateField.mem_top
  obtain ⟨g, hg, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp w113218
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [zero_div, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have w846707 : t ≠ 0 := by
    rintro rfl; rw [div_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨i, hi⟩ := w420389 g hg hg0
  obtain ⟨j, hj⟩ := w420389 t ht w846707
  rw [v.1.map_div, hi, hj] at hπ
  by_cases hu0 : u = 0
  · rw [hu0, map_zero] at hi hj hπ
    rcases i with _ | i
    · rcases j with _ | j
      · simp only [pow_zero, div_one] at hπ
        exact absurd (WithZero.exp_eq_one.mp hπ.symm) (by norm_num)
      · simp at hj; exact absurd hj w846707
    · simp at hi; exact absurd hi hg0
  · obtain ⟨mu, w952903⟩ := w091761 ((Valuation.ne_zero_iff _).mpr hu0) w573381.le
    rw [w952903, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hπ
    simp only [nsmul_eq_mul] at hπ
    have h1 : (mu : ℤ) * ((i : ℤ) - j) = 1 := by linear_combination -hπ
    rw [w952903, Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg mu) h1]

end w403962.w578840
