import P.M64389
set_option autoImplicit false

noncomputable section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}

theorem w663232 (w079641 : v972529) (w222759 : w878357) {𝒯 : Finset (Finset (w529675 g M))} (lv : w816164 g M 𝒯) {T : Finset (w529675 g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : w529675 g M} {β : ℂ → w541248 g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ w499241 g ∧ w814753 M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖v455516 M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, v455516 M c₀ (sym (β (t * I))) c = 1) :
    w470272 β := by
  obtain ⟨c, C, -, H⟩ := w222759 g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖w814753 M τ‖ ≤ B * ‖w814753 M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [v455516, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖w814753 M τ c₀‖ ^ 4 ^ g ≤ B * ‖w344779 M T τ‖ := by
      simp only [v455516, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [w990159, w177209, w809892 (w994896.w093076 w079641 γ h1).1.1]; exact e i j
theorem w798553 (w110828 : w193751) {𝒯 : Finset (Finset (w529675 g M))} {c' : ℝ} (w053045 : Base g M c' 𝒯) {c₀ : w529675 g M}
    {β : ℂ → w541248 g} {b : w541248 g} (hb : w977758 β b) {x : ℝ → w529675 g M → ℂ} {a : w529675 g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, w814753 M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = v455516 M c₀ (sym (β (t * I))) c) :
    w814753 M (sym b) c₀ ≠ 0 ∧ ∀ c, w814753 M (sym b) c = w814753 M (sym b) c₀ * a c := by
  have h1 : ∀ c, w814753 M (sym b) c = w814753 M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (w986046 w110828 hb _) ((w986046 w110828 hb _).mul (hx c)) (h.mono fun t ht => by
      change w814753 M _ c = w814753 M _ c₀ * x t c
      rw [ht.2, v455516, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := w053045.w344779 _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [w053045.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem w813185 (w079641 : v972529) {𝒯 : Finset (Finset (w529675 g M))} {c' : ℝ} (w053045 : Base g M c' 𝒯) {τ τ' : w300491 g}
    (h : τ ∈ w499241 g) (h' : τ' ∈ w499241 g) (e : w478944 (w814753 M τ) (w814753 M τ')) :
    ∃ κ ∈ w006465 g M, w217070 (2 * M) κ.1 1 ∧ τ' = v089970 κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := w053045.sep _ h _ h' e
  rcases w053045.w602365 γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : w467740 g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : v886128 ε.1 = -1 := by ext i j; simp [ε, v886128, one_apply]
  have a : ∀ x, w913766 (v886128 ε.1) x = x := fun x => by rw [q]; exact ((w079641 g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(w079641 g).1, a, one_smul]⟩),
    w994896.w545402.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, w994896.w545402.1 c, ← map_mul]; simp [ε]
  · rw [e, (w079641 g).1, (w079641 g).1, Submonoid.coe_mul, w994896.w231131,
      (((w079641 g).2.2.2 _ ((w079641 g).2.1 ε).1).2 τ h).2.2 _ ((w079641 g).2.1 γ).1, a]

theorem v054060 (w079641 : v972529) (H : w777587) (w110828 : w193751) (w222759 : w878357) (pu : w840114) (w059037 : w630782) : w719631 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β w443008 R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ w377109 T := fun i => w239502 D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => w187736 pu ((w059037 g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.w059037 i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (w665481 hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, w588642 I c₀ (v379739 (β i (x * Complex.I))) (v405800 (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (w984732.eventually w266338).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.w715738 _ ((P.w059037 i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ w819266 φ hξ D.ty⟩
  obtain ⟨w306891, ⟨𝒯, w441847, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, w053045⟩ := w441847
  have r1 : ∀ b, w977758 (fun u => w701003 false (β i u).1) b → _ := fun b hb =>
    w798553 w110828 w053045 hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have w236842 : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.w560378 i false (w663232 w079641 w222759 w441847 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and w236842).mono fun x ⟨⟨⟨p1, _, p2, _, _, w042049⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (w042049 c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (w042049 c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.w560378 i true (w663232 w079641 w222759 w441847 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and w236842).mono fun x ⟨⟨⟨_, p1, _, p2, _, w042049⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (w042049 c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (w042049 c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := w798553 w110828 w053045 hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have w694113 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, w456038, w475049, w303567⟩ := w813185 w079641 w053045 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, w694113, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, w456038, w994896.w217210.v873494 w475049 (Nat.mul_dvd_mul_left 2 w306891), b, e1, hb, ?_⟩
    rwa [w177209, ← w303567, w016746]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, w802905, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := w808102 H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := w283452 hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := w922529 S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases w512847 : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c w512847)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left w512847
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c w512847).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff w802905.ne'] at this
    rw [w950696 hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end w810138.w527224.R
