import Mathlib
import P.M15750

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w273655

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem w121725 (h1 : v575289) (w536068 : w849272) (h2b : w245845) (w957186 : w065889) (w799314 : w989819) (w040426 : w053411) (h5 : w186441)
    (w911673 : w933254) (C : w151962 X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (w562863 : w763517 C b) (hN : w759782 C α ξ) (hFI : w446365 C α ξ K c) (hF : w858669 C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : w189897 C.U (fun x => (F x, c x)))
    (w512847 : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, w401770, w770969⟩ := hN.w749805
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have w429363 : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => w401770 y (w512847 y hy).1) hx
  set w176945 : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : w176945 ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, w114966⟩ := (w799314 X _ _ _ hH).2.2 w176945 (w770969 _) hKU
  obtain ⟨B, hB⟩ := (w770969 (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(w372162 h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have w547309 : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, w043364, hex⟩ := w040426 X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (w993397 h1 hρ)) w770969 fun i => ⟨(w512847 _ i.1.2).1, w429363 _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 w887066 ζ hζ1 w413642 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(w512847 _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have w185869 : ∀ i, e i ∈ w176945 := fun i => ⟨(heU i).1, by rw [w887066 i]; exact w043364.le⟩
    have w026508 : w858669 C α (fun x => ρ x - R) :=
      w993397 h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have w630691 : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(w372162 h1 hS hF hx).fderiv_prodMk (w372162 h1 hS w026508 hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, w691869⟩ := w454279 h1 w536068 h2b w957186 w799314 h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb w562863 hN hFI (w610567 hF w026508)
      (by rw [finrank_prod, finrank_self]; omega) w176945 (w770969 _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z w922698 hz2 => (hH.2.2 x hx).1 (by
        rw [w630691 x hx] at w922698
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst w922698]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, w887066 i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have w456038 : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have w475049 : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := w413642 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [w630691 _ (heU i).1, map_add, map_add, map_smul, map_smul, w456038, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose w403562 tt w654578 hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' w087246 w105579 w358612 w862949 w343697
      have := v709014 w799314 hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' w087246 w105579 w358612 w862949 w343697
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => w403562 (p, g) = j).image fun p => tt (p, g) with hE
    have w132949 : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, w654578 _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => w403562 (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have w694113 : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', w087246, w105579, w358612⟩ := w114966 _ (w185869 (p, g))
        exact hsep p p' g s' w087246 w105579 w358612 (by rw [w694113]; exact mem_ball_self hε) (by rw [w694113]; exact w105579.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have w313712 : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', w976281, Φ, Φ', hk⟩ := w691869 j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine w911673 (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' w976281 Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨w456038, w475049, w303567, w824431, w353047, w629055⟩ := hk t ht
        obtain ⟨u1, w780697⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨w456038, w475049, w303567, w824431, w353047, w629055, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd w780697
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, w780697⟩ := w132949 j g t ht
        refine ⟨u1, ?_⟩
        have w991243 : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [w780697, w991243, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := w132949 j g t ht
        obtain ⟨p', w579066, w247127, w187560⟩ := w132949 j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le w247127.2.le
        obtain ⟨s', w087246, w105579, w358612⟩ := w114966 _ (w185869 (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (w799314 X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (w087246.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (w358612 _ (hball x hx)).1, (w358612 _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact w105579.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' w087246 w105579 w358612 (by rw [← w187560]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← w187560]; exact this)
        rw [← v0, ← w579066, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => w313712 j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end w160848.K.w273655

namespace w160848.K

open Module w273655

theorem w735267 (h1 : v575289) (w536068 : w849272) (h2b : w245845) (w957186 : w065889) (w799314 : w989819) (w040426 : w053411) (h5 : w186441)
    (w911673 : w933254) : w261240 := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb w562863 hN hFI hF w512847
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (w512847 x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, w513829, w531709⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => w610567 (w305014 h1 hN hF e) (w251131 (hA e) (by omega)))).1 hdim
  have hJ2 : w704041 C (2 * M ^ 2) J := .mono (by nlinarith) w513829
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(w372162 h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [w531709 x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, w166440⟩ := (w957186 X X C M ξ (by omega) hN).1 _ J hJ2
  have w715732 : 100 ≤ M ^ 2 := by nlinarith
  have w432643 : 10 * M ≤ M ^ 2 := by nlinarith
  have w137697 := w121725 h1 w536068 h2b w957186 w799314 w040426 h5 w911673 (C.v807956 J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 w562863) hN1 (w166440 K c hFI)
    (fun l => w119816 J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(w512847 x hx).1, (hiff x (w512847 x hx).1).2 (w512847 x hx).2.2⟩, (w512847 x hx).2.1⟩
  have w083233 : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast w137697
  have w004267 : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w754179 : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine w083233.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have w033666 : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have w087246 : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have w105579 : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [w033666]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have w358612 : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end w160848.K
