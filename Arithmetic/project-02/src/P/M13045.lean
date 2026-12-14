module
public import P.M89751
import P.M24198
import P.M32862
import P.M44814

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v875870 w439130.w534333 Real
open w439130.w056610.w637777 (w968506 w557432 v939105)

namespace w841388

variable {a : ℕ} {G : ℕ → ℕ}

theorem w086053 {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : v294081 P.K F} (hz : v407544 s N E P T z) (w : FinitePlace F)
    (hw : w877358.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, w854558 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | w854558 s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | w854558 s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, w032380 O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, w896754, w699123⟩ := key
  exact ⟨O, w896754.1, fun x hx => ⟨fun h => w896754.2 ⟨x, hx, h⟩, fun h => w699123 x ⟨hx, h⟩⟩⟩

theorem w572369 (hG : w733139 a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : w790775 a P T)
    {F : Type} [Field F] [NumberField F] {z : v294081 P.K F} (hz : w845992 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, w854558 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : w854558 h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have w739744 : h ≤ G h := by have := hG.v707039 h; omega
  have hxs : w854558 s (P.x ∘ T) x := w968506 (w739744.trans hs) hx
  have hxi : w854558 s (P.x ∘ T) x⁻¹ :=
    w968506 hs (hG.w496484 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have w171864 : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← v939105 z hxA w171864, mul_inv_cancel₀ h0, w441190.v511997]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have w135205 : w (z.val 0) = 0 := by rw [w441190.v767216, map_zero]
  refine ⟨⟨fun w538510 => ?_, (hO x hxs).1⟩, ⟨fun w573381 => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [w135205] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact w441190.w416148 O h0 ((O.valuation_le_one_iff x).mpr w538510) ((hO _ hxi).2 hlt)
  · by_contra w112245
    push_neg at w112245
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [w135205] at w112245
      exact absurd w112245 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ w112245
    exact w441190.w416148 O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem w065177 (hG : w733139 a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : w790775 a P T)
    {F : Type} [Field F] [NumberField F] {z : v294081 P.K F} (hz : w845992 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, w854558 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : w854558 h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := w572369 hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem w557505 (hG : w733139 a G) (w417225 : w539101 a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : w790775 a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : w464824 k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : v294081 P.K F} (hz : w845992 s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (w385587 : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, w854558 s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (w573381 : w012146 k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.w965591 v)) ^ e ∨ ∃ v', w012146 (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (w877358.w370835 (.inr w)) * w (z.val (P.w965591 v)) ≤ w (z.val (P.w965591 v')) := by
  have w974735 : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.w496146 hi le_rfl).trans hs
  have w800729 : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact w974735 (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, w854558 (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (w968506 (w974735 i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, w854558 (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => w572369 hG hT hz w hO (w800729 i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, w854558 (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => w065177 hG hT hz w hO (w800729 i hi) hx
  have hD : w798481.w360299 P T := hreg.2.1
  have hb : w854558 k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, w854558 k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have w791811 : w032380 O t := ⟨w385587, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have w772319 : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (w573381.1 l)).mpr (hv1 l)
  have w513829 : w854558 (G^[4] k) (P.x ∘ T) (P.w965591 v) := hG.w770456 hT hD w573381.1
  rcases w417225 k P T e r t b O v hT hreg w791811 w573381 w772319 with w619423 | ⟨v', hv', w876626, hlt⟩
  · left
    have hc : w854558 (G^[5] k) (P.x ∘ T) (b * P.w965591 v ^ e) := by
      have hw' : ∀ l, w854558 (G^[4] k) (P.x ∘ T) (![b, P.w965591 v] l) := by
        intro l
        fin_cases l
        · exact w968506 (hG.w016201 4 k) hb
        · exact w513829
      have w295639 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.w965591 v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.w965591 v ^ e) =
          aeval ![b, P.w965591 v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, w863332.w346960 _ w295639 ?_,
          w863332.w346960 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.w877084 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.w965591 v ^ e)) :=
      not_lt.mp fun w740289 => not_lt.mpr w619423 (((hiff 5 (by norm_num) _ hc).2).mpr w740289)
    have w203463 := hA 0 (by norm_num) b hb
    have w817069 := hA 4 (by norm_num) _ w513829
    rwa [v939105 z w203463 (z.A.pow_mem w817069 e), w863332.v855644 z w817069, map_mul, map_pow] at h1
  · right
    have hJ' : w854558 (G^[5] k) (P.x ∘ T) (P.w965591 v') := by
      rw [Function.iterate_succ_apply]
      exact hG.w770456 hT hD hv'.1
    have w915102 : P.w965591 v' ≠ 0 := hv'.2
    have am := hG.w496484 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.w965591 v / P.w965591 v' with hq
    have w884230 : w854558 (G^[7] k) (P.x ∘ T) q := by
      have hinv : w854558 (G^[6] k) (P.x ∘ T) (P.w965591 v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have w493113 : w854558 (G^[6] k) (P.x ∘ T) (P.w965591 v) :=
        w968506 (hG.w496146 (by norm_num) le_rfl) w513829
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ w493113 hinv).2.1
    have w008990 : O.valuation q < 1 := by
      by_contra w112245
      push_neg at w112245
      have h2 : O.valuation (P.w965591 v') ≤ O.valuation q * O.valuation (P.w965591 v') :=
        le_mul_of_one_le_left' w112245
      rw [← map_mul, hq, div_mul_cancel₀ _ w915102] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ w884230).2).mp w008990
    have w107972 : z.val (P.w965591 v) = z.val q * z.val (P.w965591 v') := by
      rw [← v939105 z (hA 7 (by norm_num) _ w884230) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ w915102]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (w876626 l), ?_⟩
    have hN := w863332.w527160 w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show w877358.w370835 (Sum.inr w : w877358 F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, w107972, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end w841388

open w841388 in
theorem w325572 : w777336.w841388 := by
  intro a G G' hS w417225 g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, w385587, hO⟩ := w086053 hz w hw
  have key : ∀ j ≤ L, ∃ u', w012146 (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.w965591 u')) ^ e ∨
        exp (j * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u)) ≤ w (z.val (P.w965591 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, w573381, hv1, w574403⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.w496146 (by omega) le_rfl
      rcases w574403 with hstop | w846333
      · exact ⟨v, w439130.w534333.w841388.w731044 hmono w573381, hv1, Or.inl hstop⟩
      · have w462811 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have w376869 : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.w324033 (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases w557505 hG w417225 hT (w439130.w534333.w841388.w671253 (hG.w016201 j g) hreg) hz.w630204
          w w385587 hO w376869 ht w573381 hv1 with hstop | ⟨v', hv', w876626, w933471⟩
        · exact ⟨v, w439130.w534333.w841388.w731044 hmono w573381, hv1, Or.inl hstop⟩
        · refine ⟨v', w462811 ▸ hv', w876626, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u))
              = exp (w877358.w370835 (.inr w)) *
                  (exp ((j : ℝ) * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (w877358.w370835 (.inr w)) * w (z.val (P.w965591 v)) :=
                mul_le_mul_of_nonneg_left w846333 (exp_pos _).le
            _ ≤ w (z.val (P.w965591 v')) := w933471
  obtain ⟨u', hu', w257856, w574403⟩ := key L le_rfl
  exact ⟨u', w439130.w534333.w841388.w731044 ((hS.w324033 (by omega : L ≤ 99 * L) g).trans hs) hu',
    w257856, w574403⟩

end w439130.w777336
