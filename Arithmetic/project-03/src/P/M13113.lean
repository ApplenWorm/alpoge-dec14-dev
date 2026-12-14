module
public import P.M39867
public import P.M56751
public import P.M49733
public import P.M99153

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace Lift
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

theorem w985936 {K : Type} [Field K] (w : Valuation K ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem w731750 {E F : Type} [Field E] [Field F] [Algebra E F] {v : Valuation F ℝ≥0} {y : F}
    {P : E[X]} (hP : P.Monic) (w795580 : P.natDegree = finrank E F) (hpos : 0 < finrank E F) (hy : E⟮y⟯ = ⊤)
    (w432456 : aeval y P = 0) (w734129 : ∀ i, v (algebraMap E F (P.coeff i)) ≤ 1)
    (w197245 : v (aeval y (derivative P)) = 1) : w940079 E v y := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral E y := .of_finite E y
  have w159613 : P = minpoly E y := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd E y w432456) ?_
    rw [w795580, ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  subst w159613
  exact ⟨hint, hy, w734129, w197245⟩

theorem w915844 {E F : Type} [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] [Algebra E F]
    [IsScalarTower w687479 E F] {s : w267866} {u : Valuation E ℝ≥0} (hu : w399005 s u) {w : Valuation F ℝ≥0}
    (hw : w.comap (algebraMap E F) = u) (c : w687479) : w (algebraMap w687479 F c) = s.v c := by
  rw [IsScalarTower.algebraMap_apply w687479 E F, ← hu.const, ← hw, Valuation.comap_apply]

theorem w541979 {E F : Type} [Field E] [Field F] [Algebra E F] {u : Valuation E ℝ≥0}
    {w : Valuation F ℝ≥0} (hw : w.comap (algebraMap E F) = u) (e : E) : w (algebraMap E F e) = u e := by
  rw [← hw, Valuation.comap_apply]

theorem w271209 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    v489398 L (-φ) x = -v489398 L φ x := by
  simp [v489398, neg_smul]

theorem w096168 (hM : w340221) {E F : Type} [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] [Algebra E F]
    [IsScalarTower w687479 E F] {g : ℕ} {φ ψ : E} {x T : Fin g → E} (h : v489398 w687479 φ x = v489398 w687479 ψ T) :
    v489398 w687479 (algebraMap E F φ) (algebraMap E F ∘ x) = v489398 w687479 (algebraMap E F ψ) (algebraMap E F ∘ T) := by
  have hc : (algebraMap E F).comp (algebraMap w687479 E) = (algebraMap w687479 F).comp (RingHom.id w687479) :=
    RingHom.ext fun c => (IsScalarTower.algebraMap_apply w687479 E F c).symm
  have h0 : ∑ j, v489398 w687479 (![φ, -ψ] j) (![x, T] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [w271209, h, add_neg_cancel]
  have h1 := (hM w687479 E w687479 F (RingHom.id w687479) (algebraMap E F) g 2 ![φ, -ψ] ![x, T] hc).1 h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  rw [w271209, add_neg_eq_zero] at h1
  exact h1

theorem w855467 (hM : w340221) (hV : w727714) (hP : w322384) (hF : w290235) {E F : Type}
    [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] [Algebra E F] [IsScalarTower w687479 E F]
    [FiniteDimensional E F] {s : w267866} {v' : Valuation E ℝ≥0} {g : ℕ} {T x : Fin g → E} {φ ψ : E} {y : F}
    (hv' : w399005 s v') (hT : w012146 v' T) (hω : v489398 w687479 φ x = v489398 w687479 ψ T)
    (hy : ∀ v : Valuation F ℝ≥0, v.comap (algebraMap E F) = v' → w940079 E v y) :
    ∃ v : Valuation F ℝ≥0, w596148 s v (v489398 w687479 (algebraMap E F φ) (algebraMap E F ∘ x)) (v' ψ) := by
  obtain ⟨v, w573381⟩ := hV E F v'
  have hc : v.comap (algebraMap E F) = v' := Valuation.ext w573381
  have he := hy v hc
  have w618899 := (hP E F s v y (hc ▸ hv') he).1
  have hfr := hF.1 E F s v y g T (hc ▸ hv') he (hc ▸ hT)
  exact ⟨v, w618899, algebraMap E F ∘ T, algebraMap E F ψ, hfr, w096168 hM hω, w573381 ψ⟩

theorem w529632 {E : Type} [Field E] [Algebra w687479 E] {s : w267866} {v : Valuation E ℝ≥0}
    (w573381 : w399005 s v) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ k : w687479, k ≠ 0 ∧ v (f * (algebraMap w687479 E k ^ n)⁻¹) = 1 := by
  obtain ⟨K, π, hS, -, hπ, -, w107972⟩ := w573381.level {f}
  obtain ⟨m, hm⟩ := w107972 f (hS (Finset.mem_coe.2 (Finset.mem_singleton_self f))) hf
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ m) hn
  have w532320 : k ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m hπ (by rw [← hk]; exact zero_pow hn.ne')
  refine ⟨k, w532320, ?_⟩
  rw [map_mul, map_inv₀, map_pow, w573381.const, ← map_pow, hk, map_zpow₀, hm,
    mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ))]

theorem w306635 {E F : Type} [Field E] [Field F] [Algebra E F] {σ : F ≃ₐ[E] F} {z c : F} {a : E}
    (ha : a ≠ 0) (hσ : σ z = c * z) (hz : E⟮z⟯ = ⊤) :
    σ (z * algebraMap E F a) = c * (z * algebraMap E F a) ∧ E⟮z * algebraMap E F a⟯ = ⊤ := by
  refine ⟨by rw [map_mul, AlgEquiv.commutes, hσ, mul_assoc], ?_⟩
  rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
  have h1 : z * algebraMap E F a * algebraMap E F a⁻¹ = z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  have h2 := mul_mem (mem_adjoin_simple_self E (z * algebraMap E F a))
    (IntermediateField.algebraMap_mem E⟮z * algebraMap E F a⟯ a⁻¹)
  rwa [h1] at h2

theorem w516306 (hC : w061316) (s : w267866) {r : ℝ≥0} (hr : r < 1) (g : ℕ) :
    ∃ c : w687479, c ≠ 0 ∧ s.v c < 1 ∧ r < s.v c ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 0 zero_lt_one
    exact ⟨c, (Valuation.ne_zero_iff _).1 h0.ne', h1, by simpa using hr⟩
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 (r ^ ((g : ℝ)⁻¹)) (NNReal.rpow_lt_one hr (by positivity))
    refine ⟨c, (Valuation.ne_zero_iff _).1 (lt_of_le_of_lt zero_le h0).ne', h1, ?_⟩
    calc r = (r ^ ((g : ℝ)⁻¹)) ^ g := (NNReal.rpow_inv_natCast_pow r hg.ne').symm
      _ < s.v c ^ g := pow_lt_pow_left₀ h0 zero_le hg.ne'

theorem w487471 (hK : w831682) (hW : w041487) (hN : w880266) (hE : w429211) :
    w506178 := by
  unfold w506178 Lift w539432
  intro hB hM hV hC hP hF hX hS hD w887421 w328628 E F _ _ _ _ _ _ s l g φ x σ t hl w795580 hσ ht
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (w795580 ▸ hl.pos)
  obtain ⟨v, t₀, hn, w654578⟩ : ∃ (v : Valuation E ℝ≥0) (t₀ : ℝ≥0), w596148 s v (v489398 w687479 φ x) t₀ ∧ t < t₀ := by
    simp only [w922246, lt_iSup_iff] at ht
    obtain ⟨v, t₀, hn, h⟩ := ht
    exact ⟨v, t₀, hn, ENNReal.coe_lt_coe.1 h⟩
  obtain ⟨T, ψ, hT, hω, hψ⟩ := ((hX E s v g).2 _ _ hn).1
  have w573381 := hT.place
  have ht₀ : 0 < t₀ := lt_of_le_of_lt zero_le w654578
  obtain ⟨ζ, z₀, hζ, hz₀, w258984, ⟨f₀, hf₀⟩, w822623⟩ := hK E F l σ hl w795580 hσ
  have w267800 : f₀ ≠ 0 := by
    rintro rfl
    exact hz₀ ((pow_eq_zero_iff hl.ne_zero).1 (by rw [← hf₀, map_zero]))
  obtain ⟨k, w532320, hf1⟩ := w529632 w573381 w267800 hl.pos
  obtain ⟨w401600, hgen⟩ := w306635 (σ := σ) (inv_ne_zero ((map_ne_zero (algebraMap w687479 E)).2 w532320)) w258984 w822623
  set z := z₀ * algebraMap E F (algebraMap w687479 E k)⁻¹ with w080598
  set f := f₀ * (algebraMap w687479 E k ^ l)⁻¹ with w388461
  have hzf : z ^ l = algebraMap E F f := by
    rw [w080598, w388461, mul_pow, ← hf₀, ← map_pow, ← map_mul, inv_pow]
  by_cases w159769 : l = s.p
  swap
  ·
    have w239942 : s.v l = 1 := ((hC s).2.2.2 l ζ hl hζ).2 w159769
    have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v → w940079 E w z := by
      intro w hw
      have hwz : w z = 1 := by
        have h : w z ^ l = 1 := by rw [← map_pow, hzf, w541979 hw, hf1]
        exact (pow_eq_one_iff_of_nonneg zero_le hl.ne_zero).1 h
      have hwl : w (l : F) = 1 := by
        rw [← map_natCast (algebraMap w687479 F), w915844 w573381 hw, w239942]
      refine w731750 (monic_X_pow_sub_C f hl.ne_zero) (by rw [natDegree_X_pow_sub_C, w795580])
        (w795580 ▸ hl.pos) hgen (by simp [hzf]) (fun i => ?_) ?_
      · rw [w541979 hw, coeff_sub, coeff_X_pow, coeff_C]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hf1]
      · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow,
          aeval_X, map_natCast, hwl, hwz, one_pow, mul_one]
    obtain ⟨w, hw⟩ := w855467 hM hV hP hF w573381 hT.frame hω het
    refine ⟨w, v ψ, 1, hw, ?_, ?_, Or.inl rfl⟩
    · rw [one_pow, mul_one, hψ]; exact w654578.le
    · rw [one_pow]; exact w985936 s.v l
  ·
    subst w159769
    set e := s.v (ζ - 1)
    have hep : e ^ (s.p - 1) = s.v s.p := ((hC s).2.2.2 s.p ζ hl hζ).1
    have w673565 : s.v s.p < 1 := s.lt
    have he0 : 0 < e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hl.one_lt)))
    have w371983 : 0 < e ^ (s.p - 1) := pow_pos he0 _
    have he1 : e < 1 := by
      by_contra h
      exact absurd w673565 (not_lt.2 (hep ▸ one_le_pow₀ (not_lt.1 h)))
    have hpp : e ^ s.p = e ^ (s.p - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le]
    obtain ⟨c, hc0, hc1, hcg⟩ := w516306 hC s ((div_lt_one ht₀).2 w654578) g
    have hcpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    set R := min (e ^ s.p / s.v c) (e ^ (s.p - 1))
    have hR : e ^ s.p < R := lt_min ((lt_div_iff₀ hcpos).2 (mul_lt_of_lt_one_right (pow_pos he0 _) hc1))
      (by rw [hpp]; exact mul_lt_of_lt_one_right w371983 he1)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (hep ▸ w673565)
    have w797648 : R * s.v c ≤ e ^ s.p := (le_div_iff₀ hcpos).1 (min_le_left _ _)
    obtain ⟨h, w420040, w869464⟩ := hD E s v g T f ζ R w573381 hT.w346957 hf1 hζ hR
    have w767044 : h ≠ 0 := by rintro rfl; simp at w420040
    obtain ⟨w759687, w172026⟩ := w306635 (σ := σ) (inv_ne_zero w767044) w401600 hgen
    have hz₂ : (z * algebraMap E F h⁻¹) ^ s.p = algebraMap E F (f / h ^ s.p) := by
      rw [mul_pow, hzf, ← map_pow, ← map_mul, inv_pow, div_eq_mul_inv]
    have w774607 : v (f / h ^ s.p) = 1 := by rw [map_div₀, map_pow, hf1, w420040, one_pow, div_one]
    rcases w869464 with w337904 | ⟨c', u, h1, h2, hu, hfu, hnp⟩
    ·
      have w774950 : ψ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hψ
        exact (not_lt_zero' (hψ ▸ w654578))
      obtain ⟨v', T', k', hv', hT', w399353, hψ', hk', w752278⟩ :=
        hN hB hC hS E s v g T ψ (f / h ^ s.p) c R hT w774950 w337904 hR1 hc0 hc1
      obtain ⟨-, w724580⟩ := w306635 (σ := σ)
        (inv_ne_zero ((map_ne_zero (algebraMap w687479 E)).2 hk')) w759687 w172026
      have w510505 : (z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap w687479 E k')⁻¹) ^ s.p =
          algebraMap E F (f / h ^ s.p / algebraMap w687479 E k' ^ s.p) := by
        rw [mul_pow, hz₂, ← map_pow, ← map_mul, inv_pow, ← div_eq_mul_inv]
      have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v' →
          w940079 E w ((z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap w687479 E k')⁻¹ - 1) /
            algebraMap w687479 F (ζ - 1)) := by
        intro w hw
        refine hE hC E F s w ζ _ _ w795580 (w915844 hv' hw) hζ w724580 w510505 ?_
        rw [← map_one (algebraMap E F), ← map_sub, w541979 hw]
        exact w752278.trans w797648
      obtain ⟨w, hw⟩ := w855467 hM hV hP hF hv' hT' (hω.trans w399353) het
      refine ⟨w, _, 1, hw, ?_, ?_, Or.inl rfl⟩
      · rw [one_pow, mul_one, map_mul, map_pow, hv'.const, hψ', hψ]
        have := (div_lt_iff₀ ht₀).1 hcg
        rw [mul_comm]; exact this.le
      · rw [one_pow]; exact w673565.le
    ·
      obtain ⟨w, hw, w688636⟩ := hW hB hM hC hV hX w887421 w328628 E F s g v T x φ ψ (f / h ^ s.p) u σ _ ζ c' w795580 hT hω hζ
        h1 h2 hu hnp w774607 hfu hz₂ w759687
      have w911698 : 0 < s.v c' := lt_of_le_of_lt zero_le h1
      refine ⟨w, _, e / s.v c', hw, ?_, ?_, Or.inr ⟨(div_lt_one w911698).2 h1, fun y => ?_⟩⟩
      · rw [hψ]; exact mul_le_mul_of_nonneg_right w654578.le zero_le
      · rw [← hep]
        exact pow_le_pow_left₀ zero_le ((le_div_iff₀ w911698).2 (mul_le_of_le_one_right zero_le h2)) _
      · rw [div_mul_eq_mul_div, le_div_iff₀ w911698]
        exact w688636 y

end Lift

public theorem w158430 : w506178 :=
  Lift.w487471 Lift.w429195 Lift.w978778 Lift.w303546 Lift.w363713

end w439130.w611278.Dual
