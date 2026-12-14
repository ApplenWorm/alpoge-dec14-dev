module
public import P.M66931
import P.M08817
import P.M83746
import P.M35996
import P.M11521

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
open w439130.w056610.w637777 (w968506 w557432 v939105 w864752)

namespace w863332

theorem w909821 {F : Type} [Field F] [NumberField F] (w : w877358 F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (v038148 c) = 1) : w.bound (v038148 a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : v038148 c = v038148 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (w538559 F).2.1 w
  rw [he, (hl (v038148 a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (v038148 a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem v855644 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [w557432 z ha, w557432 z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem w527160 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have w107972 : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero w107972).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w107972]
  set k := (WithZero.unzero w107972).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with w902749
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [w902749]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem w731044 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : w012146 g P T u) : w012146 g' P T u :=
  ⟨fun l => w968506 h (hu.1 l), hu.2⟩

theorem w346960 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : v992012 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end w863332

open w863332 in
theorem w262446 : w863332 := by
  intro G G' w922230 hL w965514 w417225 g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw w895881 hu1
  subst hQ
  have hG := w922230.1
  have hP : w260337 g P T := hreg.1
  have hT : w798481.w360299 P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, w854558 g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : w854558 g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := w037203.w293780 hP
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have w974735 : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.w324033 hi le_rfl
  have w240261 : ∀ i, i ≤ 6 → ∀ x, w854558 (G^[i] g) (P.x ∘ T) x → w854558 g₂ E.y x :=
    fun i hi x hx => w968506 (w974735 i hi) hx
  have w681389 : G g₂ ≤ G' g := w922230.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, w854558 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (w968506 (w922230.le (i := i) le_rfl (by omega)) hx)
  have w513829 : w854558 (G^[3] g) (P.x ∘ T) (P.w965591 u) :=
    (w037203.w533009 hG hL hP hT hb hu.1).1
  have hc : w854558 (G^[4] g) (P.x ∘ T) (b * P.w965591 u ^ e) := by
    have hw' : ∀ l, w854558 (G^[3] g) E.y (![b, P.w965591 u] l) := by
      intro l
      fin_cases l
      · exact w968506 (hG.w016201 3 g) hb
      · exact w513829
    have w295639 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.w965591 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.w965591 u ^ e) =
        aeval ![b, P.w965591 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, w346960 _ w295639 ?_,
      w346960 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.w877084 3 g
    omega
  obtain ⟨O, w535025, hO⟩ := w965514 E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (w974735 0 (by norm_num)))
    (fun f hf => hz f (w968506 w681389 hf)) (w909821 _ w681389 hw)
  have hunit : ∀ x, w854558 g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have w454381 : ∀ x, w854558 g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have w791811 : w032380 O t := ⟨w535025, fun j => (hO (t j) (w240261 0 (by norm_num) _ (ht j))).1.mpr (w895881 j)⟩
  rcases w417225 g P T e s t b O u hreg w791811 hu fun l => hunit _ (w240261 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    w619423 | ⟨u', hu', w257856, hlt⟩
  ·
    refine ⟨u, w731044 (w922230.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.w965591 u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr w619423 ((hO _ (w240261 4 (by norm_num) _ hc)).2.mpr h)
    have w203463 := hA 0 (by norm_num) b hb
    have w817069 := hA 3 (by norm_num) _ w513829
    rwa [v939105 z w203463 (z.A.pow_mem w817069 e), v855644 z w817069, map_mul, map_pow] at h1
  ·
    have hJ' : w854558 (G^[4] g) (P.x ∘ T) (P.w965591 u') :=
      (w037203.w533009 hG hL (w864752 (hG.w016201 1 g) hP) hT
        (w968506 (hG.w016201 1 g) hb) hu'.1).1
    have w915102 : P.w965591 u' ≠ 0 := hu'.2
    set q := P.w965591 u / P.w965591 u' with hq
    have w884230 : w854558 (G^[6] g) (P.x ∘ T) q := by
      have hinv : w854558 (G^[5] g) E.y (P.w965591 u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have w697661 : w854558 (G^[5] g) E.y (P.w965591 u) := w968506 (hG.w324033 (by norm_num) le_rfl) w513829
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ w697661 hinv).2.1
    have w008990 : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.w965591 u') ≤ O.valuation q * O.valuation (P.w965591 u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ w915102] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (w240261 6 le_rfl _ w884230)).2).mp w008990
    have w107972 : z.val (P.w965591 u) = z.val q * z.val (P.w965591 u') := by
      rw [← v939105 z (hA 6 le_rfl _ w884230) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ w915102]
    refine ⟨u', w731044 (w922230.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => w454381 _ (w240261 1 (by norm_num) _ (hu'.1 l)) (w257856 l), Or.inr ?_⟩
    have hN := w527160 w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show w877358.w370835 (Sum.inr w : w877358 F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, w107972, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end w439130.w534333
