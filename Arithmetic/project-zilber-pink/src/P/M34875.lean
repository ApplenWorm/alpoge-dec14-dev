module
public import P.M02367

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w264836
open w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone.w954366

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}


theorem w752840 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {lo hi : ℝ}
    (hlo : 0 < lo) (w930454 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂))
    {v : OnePoint (ZMod p)} (w573381 : v ∉ N) {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * w254600 p (w868153 U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (t • w255659 S n (w398937 n (U.indicator 1)) L) (w045069 S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | w846707
  · simp [w628217.w831344]
  have w217079 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr w846707
  have hhi : 0 < hi := w217079.trans_le ht
  set ξ := w045069 S n N U m E₁ E₂ with w705032
  set ε : ℝ := (N.card : ℝ)⁻¹ with w262948
  set ℓ := w254600 p (w868153 U) with w832117
  set κ := w025060 p (w868153 U) (w868153 U) with w493070
  have w595136 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr w595136
  have w316566 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (w868153 U) := (measurable_real_toNNReal).indicator hU
  have w053551 : ∀ μ, (w868153 U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [w868153, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (w930454 hμ).2 hhi.le
    · simp [w868153, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, w868153 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact w053551 μ⟩
  have w220496 : w485894 p (w868153 U) := by
    have h := (w136054 (p := p) hgm hgb).1
    rwa [w554275 hUI] at h
  have w214417 : ∀ μ, lo * (w868153 U μ : ℝ) ≤ (w868153 U μ : ℝ) * w868153 U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (w868153 U μ : ℝ) = μ := by
        simp only [w868153, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (w930454 hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (w930454 hμ).1 (hlo.le.trans (w930454 hμ).1)
    · simp [w868153, Set.indicator_of_notMem hμ]
  have w953022 : κ ≤ hi * ℓ := by
    rw [w493070, w832117]
    unfold w025060 w254600
    rw [← integral_const_mul]
    exact integral_mono (v817523 w220496 w220496) ((w698045 w220496).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (w053551 μ) (NNReal.coe_nonneg _)
  have w199864 : lo * ℓ ≤ κ := by
    rw [w493070, w832117]
    unfold w025060 w254600
    rw [← integral_const_mul]
    exact integral_mono ((w698045 w220496).const_mul lo) (v817523 w220496 w220496) w214417
  have w122429 : 0 ≤ ℓ := by
    rw [w832117]
    unfold w254600
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with w606571
  have w790181 : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have w262054 : (θ : ℝ) = t / hi := by rw [w606571, NNReal.coe_div, w790181]
  have w373074 : (θ : ℝ) * hi = t := by rw [w262054]; field_simp
  have w663229 : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [w262054, div_le_one hhi]; exact ht
    exact_mod_cast h
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have w772245 := w280586 hW hU hUI hm w316566 (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have w257914 := w999350.w291054 hE hF
  have hL' : w369767 L' := w369767.snd w257914
  have w990265 := w493426 hF
  have w749115 : w883580.Cone.v296260 p n (w352953 U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold w883580.Cone.v296260
    rw [w883580.w552995.w998725 hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [w352953]
      split_ifs with h1 h2
      · rw [w554275 hUI]
      · rw [w994027 hUI, w873373, w262948, w832117]
        push_cast
        ring
      · rw [w214466]
        unfold w254600
        simp
  set y' := θ • w255659 S n (w352953 U m (N.card : ℝ≥0)⁻¹) L' with w132041
  set z := t • w255659 S n (w398937 n (U.indicator 1)) L with w080598
  have w128125 : (hi.toNNReal : ℝ) * w530770 (w851296 W L') y' = t * ((m + ε) * ℓ) := by
    rw [w132041, w659468, w611898 S w772245 hL', w749115, w790181, ← w373074]
    ring
  have w254702 := w786636 S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * w225675 ξ ^ 2 - t * ((m + ε) * ℓ) - w225675 y' * w225675 ξ / √(M : ℝ) ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, w336062, w781847⟩ := w945056 (Fin M → ZMod (p ^ n)) I
    have w806289 := w063112.w963161 w781847
    have hind : Indep (v908891 E₁ E₂) Z := w188743 hI w806289 hIJ
    have hT : w369767 (v908891 (v908891 E₁ E₂) Z) := w250976.2 ⟨hE, w336062, hind⟩
    set w558227 := w817971 S n N U m E₁ E₂ hi.toNNReal Z with w091260
    have heq := w601111 S hW hU hUI hm hk hE hi.toNNReal w336062 w781847 hI hIJ (N := N)
    have s0 : θ * w225675 ξ ^ 2 ≤ w628217.v748064 (v343061 (K := w702044 p) p v)
        (θ • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) w558227 := by
      set u := w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with w657862
      set Φ' : OnePoint (w702044 p) → W.M.F := fun w => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂
        (Function.invFun (v343061 (K := w702044 p) p) w) with w763155
      have w474137 : ξ = (N.card : ℝ≥0)⁻¹ • v090231 p (N.map (v343061 (K := w702044 p) p)) Φ' := rfl
      have w532320 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (v343061 (K := w702044 p) p)).card := by rw [Finset.card_map]; omega
      have hs : v343061 (K := w702044 p) p v ∉ N.map (v343061 (K := w702044 p) p) := by
        rw [Finset.mem_map' ]; exact w573381
      have w592488 : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [w373074] at this
        exact w846707 (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast w663229)
      have w515433 : ((N.map (v343061 (K := w702044 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero w532320 w592488
      have hct := w054824 p (N.map (v343061 (K := w702044 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) w515433 h0 w558227
      have w423081 : w926984 p (N.map (v343061 (K := w702044 p) p)) Φ' (v343061 (K := w702044 p) p v) =
          (N.card : ℝ≥0) • u := w463505 S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ w532320]
      rw [w423081, e1] at hct
      refine le_trans ?_ hct
      have hb' := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
      have w681963 := w145082 (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ w530770 (w045069 S n N U m E₁ E₂) (w628217.w220534 _ (hi.toNNReal • w851296 W Z)) := by
        rw [w044525]
        have hg := w478053 S hW hU hUI hm hk hE (hi.toNNReal • w851296 W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr w595136).le
          (Finset.sum_nonneg fun w _ => w029824 S w336062.1 _ hb' w681963 hE w)
      have w046396 := w828581 (w045069 S n N U m E₁ E₂) (w045069 S n N U m E₁ E₂)
        (w628217.w220534 _ (hi.toNNReal • w851296 W Z))
      rw [w206583, ← heq] at w046396
      have w800715 : w225675 ξ ^ 2 ≤ w530770 ξ w558227 := by
        have h := w046396
        linarith
      have hip : w530770 (v090231 p (N.map (v343061 (K := w702044 p) p)) Φ') w558227 = N.card * w530770 ξ w558227 := by
        rw [w474137, w126598]
        push_cast
        field_simp
      rw [hip]
      have w973910 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr w592488
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * w530770 ξ w558227 / ((N.card : ℝ) / (θ : ℝ)) = θ * w530770 ξ w558227 by
        field_simp]
      exact mul_le_mul_of_nonneg_left w800715 w973910.le
    have s1 := w658018 S hW hU hUI w930454 hm hk hE hF w373074 hT.1
      (fun ω ω' h => w990265.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => w990265.2 ω ω' (congrArg Prod.fst h)) w558227
      (w072759 S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := w888772 S hW hU hUI hlo w930454 hm hk hE hF t θ hM w336062 w781847 hI hIJ
    have w624511 := w822568 S hW hU hUI hm hk hE w573381 hF hi.toNNReal t w336062 w781847 hI hIJ
    have hdist : dist w558227 (w628217.w220534 _ (hi.toNNReal • w851296 W Z)) ≤ w225675 ξ := by
      rw [w091260, heq]
      have h := w903466.w933315 ξ (w628217.w220534 _ (hi.toNNReal • w851296 W Z)) 0 (w628217.w220534 _ (hi.toNNReal • w851296 W Z))
      rw [w305512, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : w225675 y' * dist w558227 (w628217.w220534 _ (hi.toNNReal • w851296 W Z)) / √(M : ℝ) ≤ w225675 y' * w225675 ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (w603083 _)) hsq.le
    rw [← w128125]
    linarith
  have hA : θ * w225675 ξ ^ 2 - t * ((m + ε) * ℓ) ≤ w628217.v748064 (v343061 (K := w702044 p) p v) z ξ := by
    have w819175 : 0 ≤ w225675 y' * w225675 ξ := mul_nonneg (w603083 _) (w603083 _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((w225675 y' * w225675 ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : w225675 y' * w225675 ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg w819175 hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg w819175 hδ.le) hsq
    have w740289 : w225675 y' * w225675 ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : w225675 ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := w254702
  rw [hn2]
  have w456335 : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left w199864 w965683
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [w262054]; field_simp
    linarith
  have w968723 : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left w953022 w965683
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← w373074]; ring
    linarith
  have w336326 : 0 ≤ κ := (mul_nonneg hlo.le w122429).trans w199864
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have w207706 : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg w965683 w336326)
  nlinarith [f1, f2, w207706]

end w883580.w264836
