import Mathlib
import P.M36236

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w273655

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem w744554 {C : w151962 X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : w759782 C α ξ) (hα : α ≤ α') :
    w759782 C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.w749805
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem w454279 (h1 : v575289) (w536068 : w849272) (h2b : w245845) (w957186 : w065889) (w799314 : w989819) (h5 : w186441) (C : w151962 X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (w562863 : w763517 C b) (hN : w759782 C α ξ) (hFI : w446365 C α ξ K c) (hF : w858669 C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (w176945 : Set X) (hKc : IsCompact w176945) (hKU : w176945 ⊆ C.U)
    (w769612 : ∀ x ∈ C.U, F' x = 0 → x ∈ w176945)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' w976281 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (w976281 t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(w976281 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, w517617, hμ, hA, hg, w329077⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, w262778⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => w305014 h1 hN hF e)).2 hdim
  obtain ⟨N, w902749⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have w984848 : 2 * α ≤ N := by rw [w902749]; nlinarith
  have w046116 : w858669 C (6 * N) t := w251131 ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [w902749]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have w404670 : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (w262778 x).1
  have w756927 : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (w262778 x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have w074880 : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    w756927 x hx (hinj x (hE x hx).1 _ (w404670 x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, w281942⟩ := w269305 h1 hN T E fun x hx => ⟨(hE x hx).1, w756927 x hx⟩
  obtain ⟨l, -, -, hl⟩ := v207764 E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact w074880 x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have w931121 : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have w745873 : w858669 C (7 * N) a := by
    have e1 : w858669 C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA w046116
    exact w251131 ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set w015127 : X → ℝ := fun x => fderiv ℝ u x (T x) with w575570
  set w811387 : X → ℂ := fun x => fderiv ℝ a x (T x) with w838079
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with w105040
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have w477549 : w704041 C (8 * N) w015127 := .mono (by omega) ((hR _ _).1 (w013358 h1 hN (w993397 h1 hu) w046116))
  have w329890 : ∀ i, w704041 C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (w013358 h1 hN (w993397 h1 (hg i).1) w046116))
  have w736282 : w858669 C (14 * N) w811387 := w251131 (w013358 h1 hN w745873 w046116) (by omega)
  obtain ⟨w350689, w158765⟩ := (hC _ _).1 w745873
  obtain ⟨w110546, w469865⟩ := (hC _ _).1 w736282
  obtain ⟨w496364, w955620⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (w993397 h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (w811387 x).im + (-1) * ((a x).im * (w811387 x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * w015127 x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, w458178, w387727, hη⟩ := v207764 (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -w015127 y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (w931121 x hy1)) (w281942 x hy1))
      · exact neg_ne_zero.2 (w281942 x hy1))
    (1 / (2 * (|w496364| + 1) * (k + 1))) (by positivity)
  have w820528 : 2 * η * |w496364| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at w387727
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => w015127 x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * w015127 x) with hP
  have w717890 : w704041 C (M ^ 7) P := by
    have p1 : w704041 C (22 * N) ψ := .mono (by omega) (w325739 (.mul w350689 w469865) (.mul w158765 w110546) (-1))
    have p2 : w704041 C (22 * N) χ := .mono (by omega) (.mul (.add (.mul w350689 w350689) (.mul w158765 w158765)) w477549)
    refine .mono ?_ (.mul (.mul (.mul w477549 w350689) (w325739 p1 p2 (-η)))
      (w368140 fun i => w325739 (w329890 i) w477549 (-η)))
    have w715732 : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [w902749]; ring
  have w647901 : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (w281942 x hx) (w931121 x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have w154388 : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have w394474 : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have w776429 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : w759782 (C.v807956 P) (M ^ 8) ξ :=
    w744554 ((w957186 X X C α ξ hα2 hN).1 _ P w717890).1 (by omega)
  have w162599 : w830823 (C.v807956 P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (w536068 X X (C.v807956 P) (C.v807956 P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P w717890 w562863) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(w372162 h1 hS hF hx).fderiv_prodMk (w372162 h1 hS (w993397 h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → w015127 x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * w015127 x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have w820612 : w189897 (C.v807956 P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (w610567 hF
      (w251131 (w993397 h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have w846707 : t x ≠ 0 := fun h => hD (by simp [w575570, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((w262778 x).2.2 w846707)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / w015127 x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, w404670, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / w015127 x * w015127 x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.v807956 P) (M ^ 8) _ ξ F' u E hN2 w162599
    (fun l => w119816 P (.mono (by omega) (hF l))) w820612 fun x hx =>
      ⟨⟨(hE x hx).1, w647901 x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have w167635 : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(w167635 s hs).1, (w167635 s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (w015127 (σ j s))⁻¹ • T (σ j s) with hζ
  have w197245 : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, w922698, hz2⟩ := (w799314 X _ _ _ w820612).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := w167635 s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (w820612.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, w404670, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ w922698
  obtain ⟨w976281, Φ, Φ', w301880⟩ := w481949 (a0 j) (a1 j) K |w496364| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => w015127 (σ j s)) (fun s => fderiv ℝ w015127 (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) w458178.le (inv_ne_zero hw0) w820528 fun s hs => by
      obtain ⟨e1, e2, w694113, w033666⟩ := w167635 s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, w042049, w182631⟩ := hPx _ e2
      refine ⟨(w517617.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (w197245 s hs),
        (w372162 h1 hS w745873 e1).hasFDerivAt.comp_hasDerivAt s (w197245 s hs),
        (w372162 h1 hS (w993397 h1 w477549) e1).hasFDerivAt.comp_hasDerivAt s (w197245 s hs),
        (hμ _ e1).1, p2, p1, w329077 _ e1 _, ?_, ?_, fun i => ⟨(w372162 h1 hS (w993397 h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (w197245 s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply w042049
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (w015127 (σ j s))⁻¹ • w811387 (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := w955620 _ (w769612 _ e1 w694113)
        rw [w033666, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply w182631 i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (w015127 (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (w015127 (σ j s) : ℂ), w976281, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨w087246, w105579, w358612, w862949, w343697⟩ := w301880 s hs
  obtain ⟨e1, e2, -, -⟩ := w167635 s (Ioo_subset_Icc_self hs)
  refine ⟨?_, w087246, w105579, w358612, w862949, w343697.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (w197245 s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (w015127 (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end w160848.K.w273655
