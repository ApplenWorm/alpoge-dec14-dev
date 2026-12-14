module
public import P.M66931
public import P.M45925
public import P.M93377
public import P.M83746
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.V.w052580 w439130.v875870 w439130.w056610 Real

namespace w675116

variable {F : Type} [Field F] [NumberField F]

theorem w741434 {f : w877358 F → ℝ} {S : Set (w877358 F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem w069423 (hPL : w110534) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : w877358 F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : w877358 F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : w877358 F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem w874163 (hPL : w110534) (R : ℕ+) :
    (fun w : w877358 F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [w877358.bound, h1, inv_one, max_self, Real.log_one])

theorem w810898 (hC : w874488.w919304) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, w921011 P y w = finrank ℚ F * P.w372658 y := by
  classical
  have hsub : (fun w => w921011 P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show w921011 P y w = 0
    unfold w921011
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, w573381, _⟩ => hn ⟨v, w573381.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have w651705 : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, w651705]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : w874488.w621167 P y v
  · have h' : ∃ v', (Sum.inr v : w877358 F) = .inr v' ∧ w874488.w621167 P y v' := ⟨v, rfl, h⟩
    unfold w921011
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : w877358 F) = .inr v' ∧ w874488.w621167 P y v' := by
      rintro ⟨v', w573381, h''⟩
      cases w573381
      exact h h''
    unfold w921011
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem w713309 (hC : w874488.w919304) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => w921011 P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show w921011 P y w = 0
    unfold w921011
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, w573381, hm⟩ => hn ⟨v, hm, w573381.symm⟩)

omit [NumberField F] in
theorem v257294 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) {z : v294081 P.K F}
    (hz : w845992 (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.v269580 g).le.trans (hG.v269580 (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (w753611.w968506 hg (hP.2.2.1 b))
  have hq : w913216 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : w854558 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (w753611.v422543 hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(w637777.w958761 z P.x hx (P.g j)).2] at this

end w675116

namespace w675116

theorem v005872 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.w188650 g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.w877084 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.v904578 a1 a2
  have w560602 : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have w531508 : g ≤ G^[2] g := hG.w016201 2 g
  have w747348 : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have w583709 : (G (G^[3] g)).factorial ≤ G^[5] g := hG.v435866 w747348
  have w462446 : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have w810668 : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.v904578 w462446 w583709
  have w623347 : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.w016201 3 g, hL.le w747348 (by norm_num), hG.v904578 a3 w560602, hL.le (hG.v904578 a3 w531508) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.v707039 w810668 w623347) (by norm_num)⟩

end w675116

open w675116 in
theorem w584593 : w675116 := by
  intro hPL hC G G' hL hS w572634 w786050 e err w875129 g P T m k N f w768197 hD hf w029106 F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, w865866, hc1, w009678, w048693, w691974, hfac⟩ := v005872 hL g
  generalize G^[3] g = g₁ at hg1 w865866 hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have w338755 : ∀ {l : ℕ}, l ≤ G' g → w845992 l (P.x ∘ T) z := fun hl =>
    w753611.w584223 (hl.trans (Nat.le_add_left _ _)) hz
  have w953258 : w906782 g₁ P T m k f :=
    ⟨w637777.w864752 hg1 w768197.1, w768197.2.1.trans hg1, fun i => w637777.w326829 hg1 (w768197.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : w877358 F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : w877358 F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : w877358 F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : w877358 F → ℝ := fun w => w921011 P (z.val ∘ P.x) w
  set B : w877358 F → ℝ := fun w => Real.log (w.bound (v038148 (G g₁)))
  have hloc : ∀ w : w877358 F, ∃ u, w012146 (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => w786050 g₁ P T m k N f w953258 hD hf w029106 F z w (w338755 w865866)
  obtain ⟨-, w062919⟩ := w572634 g P T m k N f w768197 hD
  obtain ⟨hcf, hcs⟩ := w062919 F z (w338755 w048693)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have w350689 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := w069423 hPL (z.val ∘ f)
  have w158765 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := w069423 hPL (z.val ∘ P.x)
  have w460024 : mt.support.Finite := w713309 hC P _ (v257294 hG hS w768197.1 (w338755 w691974))
  have w486041 : ∑ᶠ w, mt w = finrank ℚ F * P.w372658 (z.val ∘ P.x) := w810898 hC P _
  have hBf : B.support.Finite := w874163 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine w753611.v831672 hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, w637777.w557432 z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have w430589 : S.Finite := (((w350689.1.union w158765.1).union hcf).union w460024).union hBf
  have w333658 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ w430589.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← w741434 w430589 fun w hw => (w333658 w hw).1]
    exact w350689.2
  have e2 : ∑ w ∈ w430589.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← w741434 w430589 fun w hw => (w333658 w hw).2.1]
    exact w158765.2
  have w694113 : ∑ w ∈ w430589.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← w741434 w430589 fun w hw => (w333658 w hw).2.2.1]
    exact hcs'
  have w033666 : ∑ w ∈ w430589.toFinset, mt w = finrank ℚ F * P.w372658 (z.val ∘ P.x) := by
    rw [← w741434 w430589 fun w hw => (w333658 w hw).2.2.2.1]
    exact w486041
  have w574061 : ∑ w ∈ w430589.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← w741434 w430589 fun w hw => (w333658 w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.v269580 g).trans_le w048693
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have w117673 : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set w810378 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set w525304 := P.w372658 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have w937357 : (∑ w ∈ w430589.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ w430589.toFinset, c w ≤ G g * (d + X) := w694113
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have w913887 : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have w660390 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | w155656
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ w430589.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ w430589.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, w574061] at hsum
    have w463900 : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have w104128 : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have w383269 : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans w117673) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left w104128 hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : w810378 ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc w810378 ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [w660390]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast w155656
    have hM : (0 : ℝ) < m := by linarith
    rcases w875129 (G' g) P T (w637777.w864752 ((hG.v269580 g).le.trans w048693) w768197.1) hD F z
      (w753611.w584223 (Nat.le_add_right _ _) hz) with hex | w596599
    · exact Or.inl hex
    right
    set ℓ : w877358 F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with w798715
    have w122429 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := w333658 w hw
      simp only [w798715, h1, h2, h3, h4]
      ring
    have w107070 : ℓ.support.Finite := w430589.subset fun w hw => by
      by_contra hn
      exact hw (w122429 w hn)
    have hbound : ∀ w : w877358 F, ∃ u : Fin P.n → P.K, (∀ i, w854558 (G' g) (P.x ∘ T) (u i)) ∧
        P.w965591 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) +
          Real.log (w.bound (v038148 (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, w513829⟩, hw⟩ := hloc w
      refine ⟨u, fun i => w753611.w968506 w865866 (hu i), w513829, ?_⟩
      have hB1 : 1 ≤ w.bound (v038148 (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have w808111 : B w ≤ Real.log (w.bound (v038148 (G' g))) :=
        Real.log_le_log (by linarith) (w753611.w311359 hPL w w865866)
      have w536209 : Real.log (w.bound (v038148 (G' g))) ≤ Real.log (w.bound (v038148 (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans w808111) hM1
      simp only [w798715]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := w596599 ℓ w107070 hbound
    rw [w741434 w430589 w122429] at hl
    have hsplit : ∑ w ∈ w430589.toFinset, ℓ w =
        (w810378 - k * X - (∑ w ∈ w430589.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * w525304 := by
      rw [← e1, ← e2, ← w033666]
      simp only [w798715, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have w087246 : w810378 - k * X - (∑ w ∈ w430589.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * w525304 + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w009678
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := w768197.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have w817308 : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have w290392 : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have w383269 : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans w117673).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have w399917 : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : w810378 ≤ m * w525304 * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have w005841 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc w810378 ≤ m * w525304 * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * w525304 * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [w660390, w005841]
      _ = _ := by ring

end w439130.w534333
