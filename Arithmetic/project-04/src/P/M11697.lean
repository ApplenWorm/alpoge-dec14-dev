module
public import P.M39924
import P.M80836
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace w387988.v622112


open UpperHalfPlane
open scoped Topology

private lemma w804929 {φ : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval (t • x) φ = t ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n = d 0 + d 1 := by
    rw [hφ.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum,
      Fin.sum_univ_two]
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hn, pow_add]
  ring

theorem w218322 {K : Subfield ℂ} (P : MvPolynomial (Fin 2) K) (τ₁ τ₂ : ℍ)
    (c : Fin 2 → K) (hc₁ : (c 0 : ℂ) = w949631 τ₁) (hc₂ : (c 1 : ℂ) = w949631 τ₂)
    (h₁ : w949631 τ₁ ≠ 0 ∧ w949631 τ₁ ≠ 1728) (h₂ : w949631 τ₂ ≠ 0 ∧ w949631 τ₂ ≠ 1728) (M : ℕ)
    (hP : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖MvPolynomial.eval ![w949631 z₁, w949631 z₂] (MvPolynomial.map K.subtype P)‖ ≤ C * ε ^ M)
    (e : Fin 2 →₀ ℕ)
    (he : (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c k)) P).coeff e ≠ 0) :
    M ≤ e 0 + e 1 := by
  classical
  obtain ⟨C, r₀, hr₀, hPb⟩ := hP
  set G : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval
    (fun k => MvPolynomial.X k + MvPolynomial.C (c k : ℂ)) (MvPolynomial.map K.subtype P) with w281082
  have w309902 : G = MvPolynomial.map K.subtype
      (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c k)) P) := by
    have w855606 := MvPolynomial.ringHom_ext
      (f := (MvPolynomial.aeval (R := ℂ) (fun k : Fin 2 => MvPolynomial.X k +
        MvPolynomial.C (c k : ℂ))).toRingHom.comp (MvPolynomial.map K.subtype))
      (g := (MvPolynomial.map K.subtype).comp (MvPolynomial.aeval (R := K) (fun k : Fin 2 =>
        MvPolynomial.X k + MvPolynomial.C (c k))).toRingHom)
      (fun r => by simp) (fun i => by simp)
    exact congrArg (fun f => f P) w855606
  have w415612 : G.coeff e ≠ 0 := by
    rw [w309902, MvPolynomial.coeff_map]
    exact fun h => he (by simpa using h)
  have hG : ∀ x : Fin 2 → ℂ, MvPolynomial.eval x G =
      MvPolynomial.eval (fun i => (c i : ℂ) + x i) (MvPolynomial.map K.subtype P) := by
    intro x
    change MvPolynomial.aeval x G = MvPolynomial.aeval (fun i => (c i : ℂ) + x i) _
    rw [w281082, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
    congr 2
    funext i
    simp [add_comm]
  have hcomp : MvPolynomial.homogeneousComponent e.degree G ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff e) h
    exact w415612 (by simpa [MvPolynomial.coeff_homogeneousComponent] using this)
  have hex : ∃ k, MvPolynomial.homogeneousComponent k G ≠ 0 := ⟨_, hcomp⟩
  set d₀ := Nat.find hex with hd₀
  have w258578 : MvPolynomial.homogeneousComponent d₀ G ≠ 0 := Nat.find_spec hex
  have w024787 : d₀ ≤ e.degree := Nat.find_min' hex hcomp
  have w800715 : ∀ k < d₀, MvPolynomial.homogeneousComponent k G = 0 :=
    fun k hk => not_not.1 (Nat.find_min hex hk)
  have w178513 : d₀ ≤ G.totalDegree := by
    by_contra h
    exact w258578 (MvPolynomial.homogeneousComponent_eq_zero _ _ (not_le.1 h))
  have w795580 : e.degree = e 0 + e 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  suffices hM : M ≤ d₀ by
    calc M ≤ d₀ := hM
      _ ≤ e.degree := w024787
      _ = e 0 + e 1 := w795580
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin 2 → ℂ,
      MvPolynomial.eval xs (MvPolynomial.homogeneousComponent d₀ G) ≠ 0 := by
    by_contra h
    exact w258578 (MvPolynomial.funext fun x => by simp [not_not.1 (not_exists.1 h x)])
  set τ : Fin 2 → ℍ := ![τ₁, τ₂] with hτ
  have hjc : ∀ i, w949631 (τ i) = (c i : ℂ) := fun i => by
    fin_cases i
    · exact hc₁.symm
    · exact hc₂.symm
  have w472461 : ∀ i, analyticOrderAt (fun z : ℂ => w949631 (ofComplex z) - w949631 (τ i)) (τ i : ℂ) =
      ((1 : ℕ) : ℕ∞) := by
    intro i
    have w713276 : w949631 (τ i) ≠ 0 ∧ w949631 (τ i) ≠ 1728 := by
      fin_cases i
      · exact h₁
      · exact h₂
    rw [w327330 (τ i)]
    simp [w713276.1, w713276.2]
  have hfac : ∀ i, ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (τ i : ℂ) ∧ φ (τ i : ℂ) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (τ i : ℂ), w949631 (ofComplex z) - w949631 (τ i) = (z - τ i) ^ 1 • φ z := by
    intro i
    have han : AnalyticAt ℂ (fun z : ℂ => w949631 (ofComplex z) - w949631 (τ i)) (τ i : ℂ) := by
      by_contra hna
      have := w472461 i
      rw [analyticOrderAt_of_not_analyticAt hna] at this
      simp at this
    exact han.analyticOrderAt_eq_natCast.1 (w472461 i)
  choose φ hφ w018247 hfg using hfac
  set u : Fin 2 → ℂ := fun i => xs i / φ i (τ i) with w657862
  have hu : ∀ i, u i * φ i (τ i) = xs i := fun i => div_mul_cancel₀ _ (w018247 i)
  set w : Fin 2 → ℝ → ℂ := fun i s => (τ i : ℂ) + (s : ℂ) * u i with hw
  set y : ℝ → Fin 2 → ℂ := fun s i => u i * φ i (w i s) with hy
  have hwc : ∀ i, Continuous (w i) := fun i =>
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hw0 : ∀ i, w i 0 = τ i := fun i => by simp [w]
  have hwt : ∀ i, Filter.Tendsto (w i) (𝓝 0) (𝓝 (τ i : ℂ)) := fun i => by
    have := (hwc i).tendsto 0
    rwa [hw0 i] at this
  have hyc : ContinuousAt y 0 := by
    refine continuousAt_pi.2 fun i => continuousAt_const.mul ?_
    exact (hφ i).continuousAt.comp_of_eq (hwc i).continuousAt (hw0 i)
  have hy0 : y 0 = xs := by
    funext i
    show u i * φ i (w i 0) = xs i
    rw [hw0, hu]
  set Φ : ℝ → ℂ := fun s => ∑ k ∈ Finset.range (G.totalDegree + 1),
    (s : ℂ) ^ (k - d₀) * MvPolynomial.eval (y s) (MvPolynomial.homogeneousComponent k G)
    with hΦ
  have w076390 : ∀ s : ℝ, (s : ℂ) ^ d₀ * Φ s = MvPolynomial.eval ((s : ℂ) • y s) G := by
    intro s
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent G]
    rw [map_sum]
    show _ * ∑ k ∈ Finset.range (G.totalDegree + 1), _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w804929 (MvPolynomial.homogeneousComponent_isHomogeneous k G)]
    by_cases hk : k < d₀
    · simp [w800715 k hk]
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hk)]
  have w120671 : Φ 0 = MvPolynomial.eval xs (MvPolynomial.homogeneousComponent d₀ G) := by
    show ∑ k ∈ Finset.range (G.totalDegree + 1), ((0 : ℝ) : ℂ) ^ (k - d₀) *
      MvPolynomial.eval (y 0) (MvPolynomial.homogeneousComponent k G) = _
    rw [hy0, Complex.ofReal_zero, Finset.sum_eq_single d₀]
    · simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · simp [w800715 k hk]
      · rw [zero_pow (Nat.sub_ne_zero_of_lt hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le w178513)) h
  have w140745 : Filter.Tendsto Φ (𝓝 0) (𝓝 (Φ 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    refine Filter.Tendsto.mul ?_ ?_
    · exact ((Complex.continuous_ofReal.pow _).tendsto 0)
    · exact ((MvPolynomial.continuous_eval _).continuousAt.comp hyc).tendsto
  set w219224 : Fin 2 → ℝ := fun i => 2 * ‖u i‖ / (τ i).im with w058584
  set w176945 : ℝ := w219224 0 + w219224 1 + 1 with hKc
  have w657669 : ∀ i, 0 ≤ w219224 i := fun i => by have := (τ i).im_pos; positivity
  have w432294 : ∀ i, w219224 i ≤ w176945 := by
    intro i
    have h0 := w657669 0
    have h1 := w657669 1
    fin_cases i
    · show w219224 0 ≤ w219224 0 + w219224 1 + 1
      linarith
    · show w219224 1 ≤ w219224 0 + w219224 1 + 1
      linarith
  have w000881 : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖Φ s‖ ≤ |C| * w176945 ^ M * s := by
    have e1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
        w949631 (ofComplex (w i s)) - w949631 (τ i) = (w i s - τ i) ^ 1 • φ i (w i s) :=
      Filter.eventually_all.2 fun i => (hwt i).eventually (hfg i)
    have e2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, (τ i).im / 2 < (w i s).im :=
      Filter.eventually_all.2 fun i =>
        ((Complex.continuous_im.tendsto _).comp (hwt i)).eventually
          (lt_mem_nhds (show (τ i).im / 2 < (τ i : ℂ).im by
            have := (τ i).im_pos
            change (τ i).im / 2 < (τ i).im
            linarith))
    have w694113 : ∀ᶠ s : ℝ in 𝓝 0, w176945 * s < r₀ := by
      have ht : Filter.Tendsto (fun s : ℝ => w176945 * s) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => w176945 * s)
      exact ht.eventually (gt_mem_nhds hr₀)
    have w033666 : ∀ᶠ s : ℝ in 𝓝 0, s < 1 := gt_mem_nhds one_pos
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds w694113,
      nhdsWithin_le_nhds w033666, self_mem_nhdsWithin] with s h1 h2 h3 h4 h5
    have h5 : 0 < s := h5
    have hpos : ∀ i, 0 < (w i s).im := fun i =>
      lt_trans (by linarith [(τ i).im_pos]) (h2 i)
    set z : Fin 2 → ℍ := fun i => ofComplex (w i s) with hz
    have w100591 : ∀ i, (z i : ℂ) = w i s := fun i => by
      show ((ofComplex (w i s) : ℍ) : ℂ) = w i s
      rw [ofComplex_apply_of_im_pos (hpos i)]
    have hdist : ∀ i, dist (z i) (τ i) ≤ w176945 * s := by
      intro i
      refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
      have hzi : (z i).im = (w i s).im := by rw [UpperHalfPlane.im, w100591]
      rw [w100591, hzi]
      have hτi := (τ i).im_pos
      have hsq : (τ i).im / 2 ≤ √((w i s).im * (τ i).im) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [h2 i]
      have hd : dist (w i s) (τ i : ℂ) = s * ‖u i‖ := by
        rw [dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h5]
      calc dist (w i s) (τ i : ℂ) / √((w i s).im * (τ i).im)
          ≤ dist (w i s) (τ i : ℂ) / ((τ i).im / 2) :=
            div_le_div_of_nonneg_left dist_nonneg (by positivity) hsq
        _ = w219224 i * s := by
          rw [hd, div_div_eq_mul_div]
          simp only [w219224]
          ring
        _ ≤ w176945 * s := mul_le_mul_of_nonneg_right (w432294 i) h5.le
    have hj : ∀ i, w949631 (z i) = (c i : ℂ) + ((s : ℂ) • y s) i := by
      intro i
      have hi := h1 i
      have hws : w i s - τ i = (s : ℂ) * u i := by simp [w]
      rw [hws, smul_eq_mul, hjc i] at hi
      show w949631 (ofComplex (w i s)) = (c i : ℂ) + (s : ℂ) * (u i * φ i (w i s))
      rw [← sub_eq_iff_eq_add', hi]
      ring
    have w483853 : ![w949631 (z 0), w949631 (z 1)] = fun i => (c i : ℂ) + ((s : ℂ) • y s) i := by
      funext i
      fin_cases i
      · exact hj 0
      · exact hj 1
    have hb := hPb (z 0) (z 1) (w176945 * s) h3 (hdist 0) (hdist 1)
    rw [w483853, ← hG, ← w076390, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h5.le] at hb
    have w462571 : s ^ M ≤ s ^ d₀ * s := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one h5.le h4.le hlt
    have hA : 0 < s ^ d₀ := by positivity
    have hfin : s ^ d₀ * ‖Φ s‖ ≤ s ^ d₀ * (|C| * w176945 ^ M * s) :=
      calc s ^ d₀ * ‖Φ s‖ ≤ C * (w176945 * s) ^ M := hb
        _ ≤ |C| * (w176945 * s) ^ M := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| * w176945 ^ M * s ^ M := by rw [mul_pow]; ring
        _ ≤ |C| * w176945 ^ M * (s ^ d₀ * s) := mul_le_mul_of_nonneg_left w462571 (by positivity)
        _ = s ^ d₀ * (|C| * w176945 ^ M * s) := by ring
    exact le_of_mul_le_mul_left hfin hA
  have hlim : Filter.Tendsto (fun s => ‖Φ s‖) (𝓝[>] 0) (𝓝 ‖Φ 0‖) :=
    w140745.norm.mono_left nhdsWithin_le_nhds
  have w537308 : Filter.Tendsto (fun s : ℝ => |C| * w176945 ^ M * s) (𝓝[>] 0) (𝓝 0) := by
    have ht : Filter.Tendsto (fun s : ℝ => |C| * w176945 ^ M * s) (𝓝 0) (𝓝 (|C| * w176945 ^ M * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto hlim w537308 w000881
  have w713276 : Φ 0 ≠ 0 := by rw [w120671]; exact hxs
  exact w713276 (norm_le_zero_iff.1 hle)

end w387988.v622112
