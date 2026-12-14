import P.M50856

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v746865
open w772194 (v506607 w142498)

variable {X : Type} {n d : ℕ}

private lemma w106973 (w183258 : v506607 n) (ρ : Fin n → ℝ) :
    v185148 w183258 ρ = univ.pi fun i => ball (w183258 i) (ρ i) := by
  ext ζ
  simp [v185148, dist_eq_norm]

private lemma w223882 (w183258 : v506607 n) (ρ : Fin n → ℝ) : IsOpen (v185148 w183258 ρ) := by
  rw [w106973]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma w561590 (w183258 : v506607 n) (ρ : Fin n → ℝ) : Convex ℝ (v185148 w183258 ρ) := by
  rw [w106973]
  exact convex_pi fun i _ => convex_ball _ _

private lemma w343001 {w183258 c : v506607 n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : w183258 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : v185148 w183258 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - w183258 i) + (w183258 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - w183258 i‖ + ‖w183258 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma w229315 {y : v506607 d} (h : w938749 y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra w713276
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm w713276, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma w483163 (a : Fin n → ℕ) (ζ : v506607 n) :
    ‖v516291 a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [v516291, norm_prod, Finset.prod_filter]

private lemma w434091 {a : Fin n → ℕ} {ζ : v506607 n} (h : v516291 a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma w382109 {a : Fin n → ℕ} {ζ : v506607 n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def v517720 (Y : v506607 (d + 2)) : v506607 (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma w208468 : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma w974119 {Y : v506607 (d + 2)} (h : Function.Injective Y) :
    Function.Injective (v517720 Y) := by
  have w254759 : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne w208468)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' w254759, sub_left_inj] at hij'

private lemma v578847 {y Y : v506607 (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : v517720 Y = y := by
  have w626790 : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← w626790, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have w597482 : Y 0 = 0 := (mul_eq_zero.1 (by rw [← w626790, h0])).resolve_left hl
  have w722820 : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [v517720, w597482, sub_zero]
  rw [w626790 j, div_eq_iff w722820]
  linear_combination (-Y j) * e1

private lemma w733955 {O : Set (v506607 n)} {Y : v506607 n → v506607 (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => v517720 (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne w208468)

private lemma w212627 [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : w450070)
    {U : w166840 X n} {T : v930162 X n} {y : X → v506607 (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C w464890 : ℝ} (hT : T.w892331 U) (hcover : T.V.v372544 π e) (hlift : w738314 y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.w746258 y a)
    (hcan : ∀ ζ ∈ T.v202846, T.J (T.ι ζ) / v516291 a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / v516291 a ζ‖ ^ 2)| ≤ w464890) (hC : 0 ≤ C * M)
    (hbound : ∀ (w183258 : v506607 n) (ρ : Fin n → ℝ) (τ : v506607 n → X'), (∀ i, 0 < ρ i) → w183258 ∈ T.v202846 →
      v185148 w183258 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).w166675 (v185148 w183258 ρ ∩ T.v202846) τ →
      (∀ ζ ∈ v185148 w183258 ρ ∩ T.v202846, π (τ ζ) = T.ι ζ) →
        ‖f (τ w183258)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι w183258)) * ‖T.J (T.ι w183258)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp w464890 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have w660042 := hT.1.1
  obtain ⟨-, hr, w291618⟩ := hT
  set w183258 := T.V.p (π z)
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have w599816 : T.r ≤ R := by linarith
  set s := T.r / R with w039754
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 w599816
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : w183258 ∈ T.v202846 := ⟨ball_subset_ball (by linarith) hball, w660042.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan w183258 hdom
  have w138407 : v516291 a w183258 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖w183258 i‖ ≤ R := by
    intro i
    have h1 : ‖w183258 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖w183258 i‖ = ‖(w183258 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖w183258 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖w183258 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have w083854 : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (w434091 w138407 h)
    · exact one_pos
  have w123418 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖w183258 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [w039754]; field_simp
    · linarith
  have w046632 : ∀ i, 0 < a i → ρ i ≤ ‖w183258 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : v185148 w183258 ρ ⊆ ball T.c (2 * T.r) := w343001 hr hball w123418
  have hO : ∀ ζ ∈ v185148 w183258 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [w046632 i hi]
  obtain ⟨l, Y, w519758, w776505, w107729, w099323⟩ := hmono
  have hinj : ∀ ζ ∈ v185148 w183258 ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine w229315 fun hg => ?_
    have h1 := (w099323 ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact w382109 (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have w341095 : T.V.w166675 {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(w223882 w183258 ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      w291618.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => w291618.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have w181343 : {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = v185148 w183258 ρ ∩ T.v202846 := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : w183258 ∈ v185148 w183258 ρ := fun i => by simpa using w083854 i
  obtain ⟨τ, hτ, w242663, w330331⟩ := lift n (d + 2) e X X' T.V y π (v185148 w183258 ρ) T.ι (fun ζ => v517720 (Y ζ)) w183258 z hcover
    hlift (w223882 w183258 ρ) (w561590 w183258 ρ) w341095 (w733955 (w776505.mono hsub) hinj)
    (fun ζ hζ => ⟨w974119 (hinj ζ hζ),
      fun hΔ => v578847 (w107729 ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [w181343] at hτ
  have hB := hbound w183258 ρ τ w083854 hdom hsub hτ fun ζ hζ => w330331 ζ hζ.1 hζ.2.2
  rw [w242663, hι] at hB
  rw [hι] at hκ hl
  have w728137 : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖v516291 a w183258‖ ^ 2 := by
    rw [w483163, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have w607588 : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + w464890) * ‖v516291 a w183258‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / v516291 a w183258‖ ^ 2 := by positivity
    have w463900 : Real.log (‖T.J (π z) / v516291 a w183258‖ ^ 2) ≤ κ (π z) + w464890 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 w463900
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖v516291 a w183258‖ ^ 2 := by positivity
  have w036682 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp w464890 * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖v516291 a w183258‖ ^ 2 ≤
        C * M * Real.exp w464890 * Real.exp (κ (π z) + φ (π z)) * ‖v516291 a w183258‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖v516291 a w183258‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [w728137]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + w464890) * ‖v516291 a w183258‖ ^ 2) :=
          mul_le_mul_of_nonneg_left w607588 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp w464890 * Real.exp (κ (π z) + φ (π z)) * ‖v516291 a w183258‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have w048101 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [w039754, ← inv_pow, inv_div]
  rw [w048101, mul_assoc (C * M * Real.exp w464890), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact w036682

theorem w762354 : w897268 := by
  intro w727006 common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, w974765⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have w895817 := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.v248192 y κ v) U.Ω := (w895817 v).2.1
  have w827205 : ContinuousOn κ U.Ω := by
    have h := (w895817 (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [w166840.v248192]
  set M : ℝ≥0 := ((U.pull π).v296260 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.v248192 y κ v (π z)))).toNNReal
    with w357003
  have hM : ((U.pull π).v296260 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.v248192 y κ v (π z)))) ≤ M := by
    rw [w357003]
    exact (ENNReal.coe_toNNReal w974765.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.v248192 y κ v) hU (hA.covers.1 γ) hφc ((w895817 v).2.2 γ)
  choose w058913 w109400 w033900 using hSB
  choose w464890 w330655 using hA.canonical
  set K : Fin N → ℝ := fun γ => w058913 γ * M * Real.exp (w464890 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with w423438
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := w109400 γ
    positivity
  have w036682 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.v248192 y κ v (π z)) := by
    intro z hz w264725
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz w264725
    have hcover : (T γ).V.v372544 π e :=
      ((w727006.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := w212627 lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (w330655 γ) (mul_nonneg (w109400 γ) M.2)
      (fun w183258 ρ τ h1 h2 h3 h4 h5 => w033900 γ X' π e f M w183258 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (w264725 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have w660042 := (w727006.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (w727006.w793227 n X' (U.pull π) w660042).2.2.2.2.2.1 f hfhol
  have w684597 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have w783857 : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.v248192 y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((w827205.comp w684597 fun _ hz => hz).add (hφc.comp w684597 fun _ hz => hz)).rexp
  have w692779 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (w692779 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((w783857 z hz).mono hsub)
    fun z' hz' => w036682 z' hz'.1 hz'.2

end w439130.w705092.v746865
