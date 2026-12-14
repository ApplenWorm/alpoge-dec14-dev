import P.M98322
import P.M10385
import P.M82906
import P.M43610
import P.M10414

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

variable {N n : ℕ}

private lemma w635371 (v : v506607 N) : 0 ≤ w142498 v := Finset.sum_nonneg fun i _ => by positivity

private lemma w087526 (v : v506607 N) : ‖v‖ ≤ Real.sqrt (w142498 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ w142498 v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma w124187 (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w322316 : w142498 (0 : v506607 N) = 0 := by simp [w142498]

private lemma w929931 (X : ℂ → v506607 N) : 0 ≤ w075430 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (w635371 _) (w635371 _)

private lemma w211992 (hG : w915377) {y : v506607 N} (hy : y ≠ 0) (V : v506607 N) {c : ℂ} (hc : c ≠ 0) :
    w189011 (c • y) (c • V) = w189011 y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma w301032 {X : ℂ → v506607 N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section w109341
variable (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ)

private lemma w841296 (hP : w245994) {x : v506607 N} {X : ℂ → v506607 N} (hX : C.v732368 x X)
    {c : ℂ} (hc : c ≠ 0) : C.v732368 x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have w713276 : w142498 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have w009678 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [w301032 hd c hz, w124187]
  field_simp

private lemma w064084 {X : ℂ → v506607 N} (hX : C.toPair.w374000 X) {c : ℂ} (hc : c ≠ 0) :
    w075430 (fun z => c • X z) = w075430 X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have w713276 : w142498 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have w009678 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [w301032 hX.1 c hz, w124187]
  field_simp

private lemma w198985 (hF : w527779) (hφ : v935088 φ) {X : ℂ → v506607 N} (hX : C.toPair.w374000 X)
    {c : ℂ} (hc : c ≠ 0) : C.v867252 δ φ (fun z => c • X z) = C.v867252 δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [w301032 hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma w556496 (hG : w915377) (hF : w527779) (hφ : v935088 φ) (ε : ℝ) {X : ℂ → v506607 N}
    (hX : C.toPair.w374000 X) {c : ℂ} (hc : c ≠ 0) : C.w464261 δ φ ε (fun z => c • X z) = C.w464261 δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [w109341.w464261, w198985 C δ φ hF hφ hX hc, w064084 C hX hc, w301032 hX.1 c h0,
    w211992 hG (hX.2 0 h0).1.1 _ hc]

private lemma w577771 {x : v506607 N} (hx : x ∈ C.v668078) : C.v732368 x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [w142498]⟩

private lemma w645146 (hF : w527779) (hφ : v935088 φ) (ε : ℝ) {x : v506607 N} (hx : x ∈ C.w715738) :
    C.w464261 δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have w365541 : C.v489398 δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [w098123]
  simp [w109341.w464261, w109341.v867252, w075430, w189011, w142498, w365541]

private lemma w076787 (hG : w915377) (hP : w245994) {x : v506607 N} {D : ℝ} (w634891 : C.toPair.w292626 x D)
    {X : ℂ → v506607 N} (hX : C.v732368 x X) : w189011 (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w966046 : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact w966046 hc
  have hdisc : C.toPair.w374000 fun z => c⁻¹ • X z := (w841296 C hP hX (inv_ne_zero hc0)).1
  have h := w634891 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [w301032 hd.1 _ h0] at h
  have he : w189011 (X 0) (deriv X 0) = w189011 x (c⁻¹ • deriv X 0) := by
    rw [← w211992 hG w966046 (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end w109341

section w109341
variable (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ)

private lemma w152924 (hG : w915377) (hP : w245994) {x : v506607 N} {D A ε : ℝ} (w634891 : C.toPair.w292626 x D)
    (hA : ∀ X, C.v732368 x X → -A ≤ C.v867252 δ φ X) {X : ℂ → v506607 N} (hX : C.v732368 x X) :
    C.w464261 δ φ ε X ≤ D + A - ε * w075430 X := by
  have h1 := w076787 C hG hP w634891 hX
  have h2 := hA X hX
  simp only [w109341.w464261]
  linarith

private lemma w894174 (hH : w316825) (hG : w915377) (hP : w245994) (hF : w527779)
    (hE : w296773) (hD : v702385) (w774246 : w970130) (hφ : v935088 φ) {x : v506607 N} {D A : ℝ} (hx : x ∈ C.v668078)
    (w634891 : C.toPair.w292626 x D) (hA : ∀ X, C.v732368 x X → -A ≤ C.v867252 δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.v503759 δ φ ε x X := by
  set S := {g | ∃ X, C.v732368 x X ∧ C.w464261 δ φ ε X = g} with hS
  have w713276 : S.Nonempty := ⟨_, fun _ => x, w577771 C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := w152924 C δ φ (ε := ε) hG hP w634891 hA hX
    nlinarith [w929931 X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.v732368 x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.w464261 δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup w713276 (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, w841296 C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [w556496 C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X w093696 w966046 w393345 using hseq
  set L := (D + A - M + 1) / ε with hL
  have w974015 : ∀ k, w075430 (X k) ≤ L := by
    intro k
    have h1 := w152924 C δ φ (ε := ε) hG hP w634891 hA (w093696 k)
    have h2 := w393345 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < w142498 x := by
    rcases (w635371 x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have w700477 : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * w142498 x ≤ w142498 (X k z) ∧ w142498 (X k z) ≤ Real.exp κ * w142498 x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := w448929.w653325 (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (w093696 k).1.1 (fun z hz => ((w093696 k).1.2 z hz).1.1) (w093696 k).2.2 (w974015 k) z hz
    rwa [w966046 k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := w700477 r hr
    exact ⟨Real.sqrt (Real.exp κ * w142498 x), fun k z hz =>
      (w087526 _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, w948063, hconv⟩ :=
    w819991.w107648 hH X (fun k => (w093696 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w569949 : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz w973184
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := w700477 ‖z‖ (by simpa using hz)
    have w654061 : Continuous (w142498 : v506607 N → ℝ) := by unfold w142498; fun_prop
    have w800715 : Real.exp (-κ) * w142498 x ≤ w142498 (Y z) :=
      ge_of_tendsto ((w654061.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [w973184, w322316] at w800715
    have : 0 < Real.exp (-κ) * w142498 x := by positivity
    linarith
  have w597482 : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [w966046] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have w359039 : C.toPair.w374000 Y :=
    w774246 N n C.toPair (fun k => X (σ k)) Y (fun k => (w093696 (σ k)).1) hconv w569949 (w597482 ▸ hx)
  obtain ⟨w817816, w450980⟩ := w884280.w005362 hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => w093696 (σ k)) (fun k => w966046 (σ k)) (fun k => w974015 (σ k)) Y w359039 hconv
  have w853905 : M ≤ C.w464261 δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, w966832⟩ := ((w450980 (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := w393345 (σ k)
    have w547779 : (K : ℝ) ≤ σ k := by exact_mod_cast w966832.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, w817816, fun Z w512847 => (le_csSup hbdd ⟨Z, w512847, rfl⟩).trans w853905⟩

end w109341

theorem w831106 : w738932 := by
  intro hH hG _ hE hP hF hD hT w774246 N n C δ φ x D hφ hx w634891 w493937 η hη
  obtain ⟨A, hA⟩ :=
    w731236.w690344 hG hP hF hD hT C δ φ hφ x w493937
  have w855606 : ∀ ε : ℝ, 0 < ε → ∃ X, C.v503759 δ φ ε x X := fun ε hε =>
    w894174 C δ φ hH hG hP hF hE hD w774246 hφ hx w634891 hA hε
  choose! w198598 hXe using w855606
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with w878028
  have he : ∀ k, 0 < e k := fun k => by positivity
  have w539203 : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [w878028, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.w464261 δ φ (e k) (w198598 (e k)) with w112074
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (w577771 C hx)
    rwa [w645146 C δ φ hF hφ _ hx.1] at this
  have w200276 : ∀ k, a k ≤ D + A := fun k => by
    have := w152924 C δ φ (ε := e k) hG hP w634891 hA (hXe (e k) (he k)).1
    nlinarith [w929931 (w198598 (e k)), he k]
  have w424931 : ∀ k, a k + e k / 2 * w075430 (w198598 (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [w112074, w109341.w464261, w539203] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have w846333 : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [w846333 m, w200276 m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have w789554 : e k ≤ η / 2 := by
    simp only [w878028]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, w198598 (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := w424931 k
    nlinarith
  · have h1 := w076787 C hG hP w634891 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (w929931 (w198598 (e k)))
    simp only [w112074, w109341.w464261] at h2
    linarith

end w439130.w772194.v795747
