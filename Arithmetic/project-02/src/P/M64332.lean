module
public import P.M61868
public import P.M80362
public import P.M21844
public import P.M11235
public import P.M13364
public import P.M59651

@[expose] public section

noncomputable section
namespace w387988.w430892.w903625
open NumberField Height Module MvPolynomial w607049 w439130.V.w618655

theorem v279246 {g r e n g₂ Gg w161820 A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + w161820) ≤ B) {hz hs w910061 L w456816 w605006 w514497 w763186 : ℝ}
    (w333658 : 0 ≤ hz) (hbc : 0 ≤ w910061) (hL : 1 ≤ L) (w125360 : w456816 ≤ d * Gg) (w690632 : 0 ≤ w456816) (w941848 : w605006 ≤ w910061)
    (w543004 : w514497 ≤ n * w605006 + (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L))
    (hS : w763186 ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L))
    (hsplit : e * hz - hs ≤ w514497 + w763186) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * w910061 + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have w860464 : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have w977972 : ((g : ℝ) + 1) * (n * Gg * d + w161820) ≤ B := by exact_mod_cast h3
  have w262360 : (0 : ℝ) ≤ L := by linarith
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have w834735 : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) w333658) (mul_nonneg w143865 (add_nonneg hbc w690632)))
      (mul_nonneg (Nat.cast_nonneg _) w262360)
  have f2 : (n : ℝ) * w605006 ≤ n * w910061 := mul_le_mul_of_nonneg_left w941848 w143865
  have w207706 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L) := mul_le_mul_of_nonneg_right hR w834735
  have w337210 : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ w333658
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have w182488 : ((g : ℝ) + 2) * n * w910061 ≤ A * w910061 := mul_le_mul_of_nonneg_right h2' hbc
  have w303567 : w456816 ≤ d * Gg * L := w125360.trans (le_mul_of_one_le_right (by positivity) hL)
  have w943060 : ((g : ℝ) + 1) * n * w456816 ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left w303567 (mul_nonneg hg1.le w143865)
  have w418733 : ((g : ℝ) + 1) * (n * Gg * d + w161820) * L ≤ B * L := mul_le_mul_of_nonneg_right w977972 w262360
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * w910061 + (g + 1) * n * w456816 + (g + 1) * w161820 * L := by ring
  have w694113 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (w910061 + w456816) + w161820 * L) := by
    ring
  have w033666 : ((g : ℝ) + 2) * n * w910061 = n * w910061 + (g + 1) * n * w910061 := by ring
  have w574061 : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * w161820 * L = (g + 1) * (n * Gg * d + w161820) * L := by ring
  rw [e1]
  linarith

theorem w335709 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (hT : v483322 G) (w099240 : w821079 G)
    (w572634 : w836880 G) (w093516 : w121545 G) (w649277 : w931010 G)
    (w289481 : w245423 G (w300917 G)) : w238269 G' (w300917 G') := by
  intro g k _ _ θ r ι _ ρ hρ ω w265480 w217862 w005232 w270241 K _ _ o ξ hg w214820 ι' _ σ e hσ hcard w619246 w875786 hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have w864562 : w767388 G := w513829.1
  have hlt : ∀ b, b < G b := (w174552 G w864562).1
  obtain ⟨hb1, hb2, w924906, -, w957859, w535042, w616095, w052579, w531877, w506356, -, -⟩ := w483221 w513829 g 0
  have w840286 : r + 1 ≤ g := w270241.2.2.2.1
  have w377046 : Fintype.card ι ≤ g := w270241.2.2.1
  have w938824 : ξ o = 1 := hg.1.2.1
  have w033666 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have w574061 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have w586233 : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have w969539 : g + 1 ≤ G^[4] g := w957859
  have w731638 : g ≤ G^[3] g := hb1.trans hb2
  have w393090 : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [w586233] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans w506356)
  obtain ⟨Φ, T, hΦ₁⟩ := w572634 g k θ r ι ρ hρ ω w265480 w217862 w005232 w270241 K o ξ hg
  have hΦ : Φ.w534570 (G^[3] g) (fun _ : Unit => θ) ∅ T := w730385 hΦ₁ hb2
  set y := w970900 (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' w450178 hσ' using w619246
  have w201214 : ∀ i, w470579 (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := w552944 ⟨σ' i, w450178 i, hσ' i⟩
    exact ⟨p, w586498 w731638 hp, he⟩
  obtain ⟨i₀, hi₀⟩ := w493976.w183499 ω hno w938824
  have he : e ≤ g := by
    have w713276 : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree w713276, ← hσ' i₀]
    exact (w266553 θ _).trans (w450178 i₀).1
  have w990578 : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, w767044, w167635⟩ := v950857 w099240 w270241.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) w990578 (by omega)
    (w968506 (by omega) (w175999 w270241.2.1 y))
    (fun l => w968506 w924906 (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, w954584, w242432, w189446⟩ := w921472 o h hh
  rw [w574061] at w954584
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have w932598 : v992012 (G^[6] g) q' :=
    w586498 w616095 (w248387 (w721313 (some o)) w954584)
  set q : MvPolynomial (Fin (r + 1)) k := w809924 θ q' with w072005
  have w221290 : q = X o * w809924 θ H := by
    simp only [w072005, hq', w809924, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [w221290]
    exact (isHomogeneous_X k o).mul (w242432 k θ)
  have w401847 : aeval ξ q ≠ 0 := by
    rw [w221290, map_mul, aeval_X, w938824, one_mul, w904455, w189446 K _ ξ w938824]
    exact w767044
  have hcos := w289481 (G^[6] g) k θ r ι Unit ρ hρ ω w265480 w217862 w005232 (w660724 w270241 (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', w932598, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', w586498 w393090 w932598, rfl⟩, hqhom, w401847, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w027410, w900836⟩ := w483221 w513829 g (finrank ℚ F)
  have hbc := ω.w522358 z
  have hL := w473788.w466381 F
  have w827268 := logHeight_nonneg z
  have w207662 := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.w662836 fun _ : Unit => q := (w473788.v294081.v753664.w660725 (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold w300917 at h' ⊢
      rw [w586233] at h'
      have w456038 : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.w166049 z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' w827268 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w506356
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast w900836
      push_cast at c1 c2
      have w475049 : (g : ℝ) * (G^[7] g * ω.w166049 z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.w166049 z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have w303567 : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) w827268
      nlinarith
  · right
    have w884877 : z o ≠ 0 := fun h0 => hqz (by rw [w221290]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (w473788.v294081.v753664.v754373 hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self w884877
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact w493976.w205920 ω hρ hg z hzρ w884877
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, w493976.w465852 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w884877)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← w189446 F _ x hxo, ← w904455]
      intro h0
      exact hxq (by rw [w221290, map_mul, h0, mul_zero])
    obtain ⟨w880167, hD, w212091, w041178⟩ := w167635 F x hspec hxh
    have hD' : w451606 (G (G^[3] g)) y w880167 := by rw [w033666]; exact hD
    have hmem : ∀ a, w854558 (G^[4] g) y a → a ∈ w880167.A := fun a ha => (hD a ha).1
    have w211035 : algebraMap k K θ ∈ w880167.A := hmem _ (w968506 (by omega) (w175999 w270241.2.1 y))
    have w892859 : ∀ l, ξ l ∈ w880167.A := fun l => hmem _ (w968506 w924906 (hΦ.2.2.2.2.2.2 l).1)
    have w585670 : ∀ i, w880167.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (w610624 w880167 w211035 w212091 ξ w892859 (σ' i)).2]
      exact congrArg (fun f => aeval f (w809924 θ (σ' i))) (funext w041178)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, w470579 g (fun _ : Unit => θ) p →
        w854558 (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      w615998.w722959 hT w864562 hΦ₁ hb (w648185 hb1 hp)
    have w455812 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [w938824]; exact one_ne_zero) _ (w552944 ⟨σ' i₀, w450178 i₀, hσ' i₀⟩)
      have w474137 : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [w938824, div_one]
      rw [w474137] at hs
      rw [← w585670]
      exact (hD _ (w968506 w924906 hs)).2 hi₀
    have w003287 : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ w880167.A ∧ w880167.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have w529691 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨w529691, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ w880167.A := hmem _ (by rw [← w033666]; exact w615998.w064642 hT hΦ w529691 l)
      refine ⟨hA, ?_⟩
      have hm := w493976.v939105 w880167 hA (w892859 b)
      rw [div_mul_cancel₀ _ w529691, w041178, w041178] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have w038092 : ∀ b, x b ≠ 0 → ∀ i, w880167.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := w003287 b hxb
      rw [← hσ' i, (w610624 w880167 w211035 w212091 _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (w809924 θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, w364621, hT₀, hS, hsplit⟩ := w493976.w455671 ω σ hσ x hxo i₀ w455812
    have w543004 := w093516 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ w214820 ι' σ e hσ (hcard.trans w731638) w201214
      hno F w880167 hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero w884877)
    have w208284 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, w493976.w465852 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero w884877))
    have w466022 : ω.w166049 x = ω.w166049 z := by
      rw [hxs]
      exact w493976.w288797 ω z (inv_ne_zero w884877)
    have w162088 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.w166049 z := by
      have h := w782690.w198793 ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← w466022]
      exact e1.symm.le.trans (by convert h)
    simp only [v231767, w473788.w496685, w041178, w585670, w212091, w033666, Fintype.sum_unique] at w543004
    rw [hhx, w466022] at w543004
    rw [hhx, w208284] at hsplit
    set w053045 : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have w536415 : ∀ w ∈ S, w364621 w ∈ w053045 := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set w252930 : ℝ := ω.w496685 G (G^[3] g) (fun _ : Unit => w880167.val (algebraMap k K θ)) fun l => w880167.val (ξ l) with w460386
    have hint : ∀ b ∈ w053045, ∑ w ∈ S.filter (fun w => w364621 w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (w364621 w)) (σ i))) ≤ w252930 := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨w529691, hc⟩ := w003287 b hxb
      have hI := w649277 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ w529691 ι' σ (hcard.trans w731638)
        (fun i => hsize b w529691 _ (w552944 ⟨σ' i, w450178 i, hσ' i⟩))
        (w493976.w083411 ω hρ hg.1 Φ w875786 hΛ w529691) F w880167 hD' (S.filter fun w => w364621 w = b)
        (fun w hw l => by
          obtain ⟨w945463, w351557⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← w351557]
          exact (hS w w945463).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [w038092 b hxb]
    have w956764 : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (w364621 w)) (σ i))) ≤ (r + 1) * w252930 := by
      rw [← Finset.sum_fiberwise_of_maps_to w536415]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have w834735 : 0 ≤ w252930 := by
        have a1 := logHeight_nonneg (fun l => w880167.val (ξ l))
        have a2 := ω.w522358 (fun l => w880167.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (w880167.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := w473788.w466381 F
        simp only [w460386, w473788.w496685]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have w382820 : (w053045.card : ℝ) ≤ r + 1 := by
        have : w053045.card ≤ r + 1 := (Finset.card_le_univ w053045).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right w382820 w834735
    have w262070 : w252930 = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.w166049 z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [w460386, w473788.w496685, w041178, w212091, w033666, Fintype.sum_unique]
      rw [hhx, w466022]
    rw [w262070] at w956764
    exact v279246 (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (w161820 := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := w300917 G' g (finrank ℚ F)) (d := finrank ℚ F) w840286 w535042 w531877 (by unfold w300917; exact w027410) w827268 hbc hL
      (w443546 hT w270241.2.1 F) (zero_le_logHeight₁ _) w162088 w543004 w956764 hsplit

end w387988.w430892.w903625
