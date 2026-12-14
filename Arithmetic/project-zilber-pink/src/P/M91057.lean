import P.M00384

set_option autoImplicit false

open Complex Filter Topology Metric Function Function.Periodic Matrix
open w810138.w468798 (w541248 w612121 sym w624951 v017302)

namespace w810138.w527224

local notation "I∞" => comap Complex.im atTop

theorem w662512 (h : ℝ) (hh : 0 < h) (w : ℂ → ℂ) (w225970 : Periodic w h)
    (w933590 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ w u) (w180909 : ∀ u : ℂ, 0 < u.im → 0 < (w u).im)
    (w330920 : ∀ u : ℂ, u.im ≤ 0 → w u = 0) : ∃ L : ℂ, 0 < L.im ∧ Tendsto w I∞ (𝓝 L) := by
  have w713276 : ∀ u : ℂ, w u + I ≠ 0 := fun u => by
    by_cases hu : 0 < u.im
    · intro h0
      have := w180909 u hu
      have h1 : (w u + I).im = 0 := by rw [h0]; simp
      simp at h1; linarith
    · rw [w330920 u (not_lt.1 hu)]; simp
  set c : ℂ → ℂ := fun u => (w u - I) / (w u + I) with hc
  have w490296 : Periodic c h := fun u => by simp only [hc, w225970 u]
  have w970300 : ∀ u : ℂ, 0 < u.im → ‖c u‖ < 1 := fun u hu => by
    have w588651 := w180909 u hu
    rw [hc, norm_div, div_lt_one (norm_pos_iff.2 (w713276 u))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  have hc_le : ∀ u : ℂ, ‖c u‖ ≤ 1 := fun u => by
    by_cases hu : 0 < u.im
    · exact (w970300 u hu).le
    · simp [hc, w330920 u (not_lt.1 hu)]
  have w082118 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ c u := fun u hu =>
    ((w933590 u hu).sub_const I).div ((w933590 u hu).add_const I) (w713276 u)
  have h_hol : ∀ᶠ z in I∞, DifferentiableAt ℂ c z := by
    have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
    exact this.mono fun z hz => w082118 z hz
  have h_bd : BoundedAtFilter I∞ c := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    simpa using hc_le u
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  set G := cuspFunction h c with hG
  have w736210 : DifferentiableAt ℂ G 0 := differentiableAt_cuspFunction_zero hh w490296 h_hol h_bd
  have hlim : Tendsto c I∞ (𝓝 (G 0)) := tendsto_at_I_inf hh w490296 h_hol h_bd
  have w305340 : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam h q).im ∧ G q = c (invQParam h q) := by
    intro q hq w190203
    have w094685 : ‖q‖ < 1 := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [im_invQParam]
      have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 w190203) w094685
      have h2 : 0 < 2 * Real.pi := by positivity
      have : -h / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
      nlinarith
    · rw [hG, cuspFunction_eq_of_nonzero _ _ w190203]
  have w492614 : DifferentiableOn ℂ G (ball 0 1) := fun q hq => by
    by_cases w190203 : q = 0
    · subst w190203; exact w736210.differentiableWithinAt
    · obtain ⟨w588651, -⟩ := w305340 q hq w190203
      have := differentiableAt_cuspFunction hh.ne' w490296 (w082118 _ w588651)
      rw [qParam_right_inv hh.ne' w190203] at this
      exact this.differentiableWithinAt
  have w063022 : ‖G 0‖ < 1 := by
    have hle : ‖G 0‖ ≤ 1 := by
      have := hlim.norm
      exact le_of_tendsto this (Eventually.of_forall fun u => hc_le u)
    by_contra hnot
    have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.1 hnot)
    have hmax : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun q hq => by
      show ‖G q‖ ≤ ‖G 0‖
      rw [h1]
      by_cases w190203 : q = 0
      · rw [w190203, h1]
      · obtain ⟨w588651, he⟩ := w305340 q hq w190203; rw [he]; exact (w970300 _ w588651).le
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball w492614 (mem_ball_self one_pos) hmax
    have hq : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp [mem_ball]; norm_num
    obtain ⟨w588651, he⟩ := w305340 _ hq (by norm_num)
    have := heq hq
    simp only [Function.const_apply] at this
    have h2 := w970300 _ w588651
    rw [← he, this, h1] at h2
    exact lt_irrefl _ h2
  have w596979 : (1 : ℂ) - G 0 ≠ 0 := fun h0 => by
    have : G 0 = 1 := by linear_combination -h0
    rw [this, norm_one] at w063022; exact lt_irrefl _ w063022
  refine ⟨I * ((1 + G 0) / (1 - G 0)), ?_, ?_⟩
  ·
    have hns : 0 < Complex.normSq (1 - G 0) := Complex.normSq_pos.2 w596979
    have hsq : Complex.normSq (G 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (G 0)]
    have key : (I * ((1 + G 0) / (1 - G 0))).im = (1 - Complex.normSq (G 0)) / Complex.normSq (1 - G 0) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
      congr 1
      simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.normSq_apply]
      ring
    rw [key]
    exact div_pos (sub_pos.2 hsq) hns
  · have w000881 : ∀ᶠ u in I∞, w u = I * ((1 + c u) / (1 - c u)) := by
      have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
      refine this.mono fun u hu => ?_
      have h2 : (1 : ℂ) - c u ≠ 0 := fun h0 => by
        have : c u = 1 := by linear_combination -h0
        have := w970300 u hu; rw [‹c u = 1›, norm_one] at this; exact lt_irrefl _ this
      rw [← mul_div_assoc, eq_div_iff h2, hc]
      field_simp [w713276 u]
      ring
    refine Tendsto.congr' (EventuallyEq.symm w000881) ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hlim).div (tendsto_const_nhds.sub hlim) w596979)


def w181044 {g : ℕ} (k l : Fin g) : w612121 g :=
  if h : k ≤ l then ⟨(k, l), h⟩ else ⟨(l, k), le_of_not_ge h⟩

theorem w467060 {g : ℕ} (x : w541248 g) (k l : Fin g) : sym x k l = x (w181044 k l) := by
  unfold sym w181044; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem w354363 {g : ℕ} (x : w541248 g) (k l : Fin g) : sym x k l = sym x l k := by
  rw [w467060, w467060]
  unfold w181044
  by_cases h1 : k ≤ l <;> by_cases h2 : l ≤ k
  · have : k = l := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

def w436191 {g : ℕ} (a b : Fin g → ℝ) (x : w541248 g) : ℂ := ∑ k, ∑ l, ((a k * b l : ℝ) : ℂ) * sym x k l

theorem w376447 {g : ℕ} (a b : Fin g → ℝ) (x : w541248 g) :
    w436191 (a + b) (a + b) x = w436191 a a x + w436191 b b x + 2 * w436191 a b x := by
  have hs : w436191 b a x = w436191 a b x := by
    unfold w436191
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [w354363 x l k]; push_cast; ring
  have e : w436191 (a + b) (a + b) x = w436191 a a x + w436191 a b x + w436191 b a x + w436191 b b x := by
    unfold w436191
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e, hs]; ring

theorem w199643 {g : ℕ} (x : w541248 g) (i j : Fin g) :
    w436191 (Pi.single i 1) (Pi.single j 1) x = sym x i j := by
  unfold w436191
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem w939451 {g : ℕ} (x : w541248 g) (p : w612121 g) :
    x p = (w436191 (Pi.single p.1.1 1 + Pi.single p.1.2 1) (Pi.single p.1.1 1 + Pi.single p.1.2 1) x -
      w436191 (Pi.single p.1.1 1) (Pi.single p.1.1 1) x - w436191 (Pi.single p.1.2 1) (Pi.single p.1.2 1) x) / 2 := by
  rw [w376447, w199643 x p.1.1 p.1.2]
  have : x p = sym x p.1.1 p.1.2 := by
    rw [w467060]; unfold w181044; rw [dif_pos p.2]
  rw [this]; ring

theorem w064421 {g : ℕ} (x : w541248 g) (v : Fin g → ℝ) :
    (w436191 v v x).im = star v ⬝ᵥ ((sym x).map im *ᵥ v) := by
  unfold w436191
  simp only [Complex.im_sum, star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.im_ofReal_mul]; ring

theorem w999982 {g : ℕ} (x : w541248 g) (hx : x ∈ w624951 g) (v : Fin g → ℝ) (w573381 : v ≠ 0) : 0 < (w436191 v v x).im := by
  rw [w064421]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hx.2).2 w573381

theorem w089577 {g : ℕ} (v : Fin g → ℝ) : Continuous (fun x : w541248 g => w436191 v v x) := by
  simp only [w436191, w467060]
  fun_prop

theorem w482235 {g : ℕ} (i j : Fin g) : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin g → ℝ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  by_cases hij : j = i
  · subst hij; norm_num at h1
  · norm_num [Pi.single_apply, hij, Ne.symm hij] at h1

theorem w072248 {m : ℕ} (hm : 0 < m) (e : ℝ) (he : e = Real.exp (-2 * Real.pi * 1 / m)) :
    0 < 1 - e ∧ 1 ≤ (1 + e) / (1 - e) ∧ (1 + e) / (1 - e) ≤ 4 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a : ℝ := 2 * Real.pi / m with ha
  have ha0 : 0 < a := by positivity
  have w284325 : e = Real.exp (-a) := by rw [he, ha]; congr 1; ring
  have he0 : 0 < e := by rw [w284325]; exact Real.exp_pos _
  have he1 : e < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    rw [w284325]; exact h
  have w851269 : e * (1 + a) ≤ 1 := by
    have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    rw [w284325]; nlinarith [Real.exp_pos (-a)]
  have w960052 : a * m = 2 * Real.pi := by rw [ha]; field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    by_cases w740289 : e ≤ 1 / 2
    · nlinarith
    · have h3 : e * m + 2 * Real.pi * e ≤ m := by nlinarith [w851269, w960052, hm0]
      push_neg at w740289
      nlinarith


theorem w443008 : w908051 := by
  intro w329223 w445248 g m β hβ hmaps hm hper
  have hh : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let β' : ℂ → w541248 g := fun u => if 0 < u.im then β u else 0
  have w857771 : ∀ u : ℂ, 0 < u.im → β' u = β u := fun u hu => if_pos hu
  have w664880 : ∀ u : ℂ, u.im ≤ 0 → β' u = 0 := fun u hu => if_neg (not_lt.2 hu)
  have w229796 : Periodic β' (m : ℝ) := fun u => by
    have e : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
    by_cases hu : 0 < u.im
    · have hu' : 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      rw [w857771 _ hu', w857771 _ hu, e]; exact hper u hu
    · have hu' : ¬ 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      simp only [β', if_neg hu, if_neg hu']
  have w675720 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ β' u := fun u hu => by
    have w000881 : β' =ᶠ[𝓝 u] β := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hu] with z hz
      exact w857771 z hz
    exact ((hβ u hu).differentiableAt).congr_of_eventuallyEq w000881
  have hw : ∀ v : Fin g → ℝ, v ≠ 0 → ∃ L : ℂ, 0 < L.im ∧ Tendsto (fun u => w436191 v v (β' u)) I∞ (𝓝 L) :=
    fun v w573381 => w662512 (m : ℝ) hh _ (fun u => by simp only [w229796 u])
      (fun u hu => by
        have hd := w675720 u hu
        have e : (fun u => w436191 v v (β' u)) =
            fun u => ∑ k : Fin g, ∑ l : Fin g, ((v k * v l : ℝ) : ℂ) * β' u (w181044 k l) := by
          funext u; simp only [w436191, w467060]
        rw [e]
        first
        | (apply DifferentiableAt.sum; intro k _; apply DifferentiableAt.sum; intro l _
           exact (differentiableAt_pi.1 hd _).const_mul _)
        | fun_prop)
      (fun u hu => by rw [w857771 u hu]; exact w999982 _ (hmaps hu) v w573381)
      (fun u hu => by rw [w664880 u hu]; simp [w436191, w467060])
  have w721131 : ∀ p : w612121 g, ∃ ℓ : ℂ, Tendsto (fun u => β' u p) I∞ (𝓝 ℓ) := fun p => by
    obtain ⟨L1, -, h1⟩ := hw _ (w482235 p.1.1 p.1.2)
    obtain ⟨L2, -, h2⟩ := hw (Pi.single p.1.1 1) (by simp)
    obtain ⟨w556393, -, h3⟩ := hw (Pi.single p.1.2 1) (by simp)
    refine ⟨(L1 - L2 - w556393) / 2, ?_⟩
    have e : (fun u => β' u p) = fun u => (w436191 (Pi.single p.1.1 1 + Pi.single p.1.2 1)
        (Pi.single p.1.1 1 + Pi.single p.1.2 1) (β' u) - w436191 (Pi.single p.1.1 1) (Pi.single p.1.1 1) (β' u) -
        w436191 (Pi.single p.1.2 1) (Pi.single p.1.2 1) (β' u)) / 2 := funext fun u => w939451 (β' u) p
    rw [e]; exact ((h1.sub h2).sub h3).div_const 2
  choose ℓ hℓ using w721131
  have w108647 : Tendsto β' I∞ (𝓝 ℓ) := tendsto_pi_nhds.2 hℓ
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  have w418305 : ℓ ∈ w624951 g := by
    refine ⟨Matrix.IsSymm.ext fun i j => w354363 ℓ j i, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ⦃x⦄ hx => ?_⟩⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [w354363 ℓ i j]
    · obtain ⟨L, hL, hT⟩ := hw x hx
      have hT' : Tendsto (fun u => w436191 x x (β' u)) I∞ (𝓝 (w436191 x x ℓ)) :=
        ((w089577 x).tendsto ℓ).comp w108647
      have := tendsto_nhds_unique hT' hT
      rw [← w064421, this]; exact hL
  have w941772 : w977758 β ℓ := by
    refine ⟨w418305, ?_⟩
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop I∞ := by
      rw [tendsto_comap_iff]
      have : (Complex.im ∘ fun y : ℝ => (y : ℂ) * I) = id := funext fun y => by simp
      rw [this]; exact tendsto_id
    refine (w108647.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply]
    rw [w857771 _ (by simpa using hy)]
  have w576170 : ∀ p : w612121 g, Periodic (fun u => β' u p) (m : ℝ) := fun p u => congrFun (w229796 u) p
  have w000881 : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  have w938110 : ∀ p : w612121 g, ∀ᶠ z in I∞, DifferentiableAt ℂ (fun u => β' u p) z := fun p =>
    w000881.mono fun z hz => differentiableAt_pi.1 (w675720 z hz) p
  have w700477 : ∀ p : w612121 g, BoundedAtFilter I∞ (fun u => β' u p) := fun p => (hℓ p).isBigO_one ℝ
  set F : ℂ → w541248 g := fun q p => cuspFunction (m : ℝ) (fun u => β' u p) q with w517647
  have hF0 : F 0 = ℓ := funext fun p =>
    tendsto_nhds_unique (tendsto_at_I_inf hh (w576170 p) (w938110 p) (w700477 p)) (hℓ p)
  have hinv : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam (m : ℝ) q).im := fun q hq w190203 => by
    have w094685 : ‖q‖ < 1 := by simpa using hq
    rw [im_invQParam]
    have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 w190203) w094685
    have h2 : 0 < 2 * Real.pi := by positivity
    have : -(m : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    nlinarith
  have w142556 : DifferentiableOn ℂ F (ball 0 1) := by
    refine differentiableOn_pi.2 fun p q hq => ?_
    by_cases w190203 : q = 0
    · subst w190203
      exact (differentiableAt_cuspFunction_zero hh (w576170 p) (w938110 p) (w700477 p)).differentiableWithinAt
    · have := differentiableAt_cuspFunction hh.ne' (w576170 p) (differentiableAt_pi.1 (w675720 _ (hinv q hq w190203)) p)
      rw [qParam_right_inv hh.ne' w190203] at this
      exact this.differentiableWithinAt
  have w412272 : Set.MapsTo F (ball 0 1) (w624951 g) := fun q hq => by
    by_cases w190203 : q = 0
    · rw [w190203, hF0]; exact w418305
    · have e : F q = β (invQParam (m : ℝ) q) := by
        funext p
        show cuspFunction (m : ℝ) (fun u => β' u p) q = _
        rw [cuspFunction_eq_of_nonzero _ _ w190203, w857771 _ (hinv q hq w190203)]
      rw [e]; exact hmaps (hinv q hq w190203)
  set t : ℂ := qParam (m : ℝ) I with ht
  have w147913 : ‖t‖ = Real.exp (-2 * Real.pi * 1 / m) := by rw [ht, norm_qParam]; simp
  have w802162 : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact norm_qParam_lt_one hh (by simp)
  have w261015 : F t = β I := by
    funext p
    show cuspFunction (m : ℝ) (fun u => β' u p) (qParam (m : ℝ) I) = _
    rw [eq_cuspFunction hh.ne' (w576170 p) I, w857771 I (by simp)]
  have w112801 : (⟨0, 1, F⟩ : w901829 g).v014755 := ⟨one_pos, w142556.analyticOnNhd isOpen_ball, w412272⟩
  have hE := w329223 g ⟨0, 1, F⟩ w112801 t w802162
  dsimp only at hE
  simp only [sub_zero] at hE
  rw [hF0, w261015, w147913] at hE
  obtain ⟨hK0, hK1, w156710⟩ := w072248 hm _ rfl
  obtain ⟨C, -, w214820⟩ := w445248 g
  have w718680 : sym ℓ ∈ w499241 g := w418305
  have w939158 : sym (β I) ∈ w499241 g := hmaps (show (0 : ℝ) < I.im by simp)
  obtain ⟨-, -, -, h4⟩ := w214820 (sym ℓ) w718680
  obtain ⟨-, h5⟩ := h4 (sym (β I)) w939158
  have hsymm := (h5 _ hK1 hE).1
  obtain ⟨-, -, -, w110434⟩ := w214820 (sym (β I)) w939158
  obtain ⟨-, w095809⟩ := w110434 (sym ℓ) w718680
  have hfin := (w095809 _ hK1 hsymm).2.1 _ w156710
  refine ⟨ℓ, w941772, ?_⟩
  first | exact hfin | (convert hfin using 1; push_cast; ring)

end w810138.w527224
