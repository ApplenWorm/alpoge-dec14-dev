import P.M40020

noncomputable section

open Set Real

namespace w439130.w705092.Order

private lemma w010292 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    circleMap 0 (r ^ (e : ℝ)⁻¹) α ^ e = circleMap 0 r (e * α) := by
  rw [circleMap_zero_pow, Real.rpow_inv_natCast_pow hr.le he.ne']

private lemma w158297 (b : Option ℂ) {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    w946858 b e (circleMap 0 (r ^ (e : ℝ)⁻¹) θ) = v549216 b r (e * θ) := by
  have hc := w010292 he hr θ
  cases b with
  | none => simp only [w946858, v549216, Option.elim, hc]
  | some c =>
    simp only [w946858, v549216, Option.elim]
    rw [hc]
    simp [circleMap]

private lemma w075856 (e : ℕ) (ρ θ : ℝ) (j : ℕ) :
    circleMap 0 ρ ((θ + 2 * π * j) / e) = circleMap 0 ρ (θ / e) * Complex.exp (2 * π * Complex.I / e) ^ j := by
  simp only [circleMap_zero]
  rw [← Complex.exp_nat_mul, mul_assoc (ρ : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma w482807 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) {t : ℂ}
    (ht : t ^ e = circleMap 0 r θ) : ∃ j < e, t = circleMap 0 (r ^ (e : ℝ)⁻¹) ((θ + 2 * π * j) / e) := by
  have hρ : r ^ (e : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hw : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ≠ 0 := circleMap_ne_center hρ
  have hwe : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ^ e = circleMap 0 r θ := by
    rw [w010292 he hr, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')]
  have h1 : (t / circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e)) ^ e = 1 := by
    rw [div_pow, ht, hwe, div_self (circleMap_ne_center hr.ne')]
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨j, hj, hζ⟩ := (Complex.isPrimitiveRoot_exp e he.ne').eq_pow_of_pow_eq_one h1
  exact ⟨j, hj, by rw [w075856, hζ, mul_div_cancel₀ _ hw]⟩

private lemma w721091 {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.w038698 β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ v852754 C) (θ : ℝ) (i : Fin k) (t : ℂ)
    (ht : t ∈ w940834 (e i) r₀) (h : w946858 (β i) (e i) t = v549216 b r θ) :
    β i = b ∧ t ^ e i = circleMap 0 r θ := by
  obtain ⟨w937546, hroots, w234761, -⟩ := hE
  obtain ⟨w846707, w592256⟩ := ht
  have hte : ‖t ^ e i‖ < r₀ := by rwa [norm_pow]
  have w961261 : 0 < ‖t ^ e i‖ := norm_pos_iff.mpr (pow_ne_zero _ w846707)
  have hinv : r₀⁻¹ < ‖(t ^ e i)⁻¹‖ := by
    rw [norm_inv]; exact inv_strictAnti₀ w961261 hte
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rcases w211779 : β i with _ | c' <;> rcases b with _ | c <;>
    simp only [w946858, v549216, w211779, Option.elim] at h ⊢
  · exact ⟨trivial, inv_injective h⟩
  · exfalso
    have hc := (hroots c (hb c rfl)).1
    have w672386 : circleMap c r θ = c + circleMap 0 r θ := by rw [← circleMap_sub_center c r θ]; ring
    have : ‖circleMap c r θ‖ ≤ ‖c‖ + r := by
      rw [w672386]; exact (norm_add_le _ _).trans_eq (by rw [hnc])
    rw [← h] at this
    linarith
  · exfalso
    have hc := (hroots c' ((w234761 i).2.1 c' w211779)).1
    have h2 : ‖(circleMap 0 r θ)⁻¹‖ = r⁻¹ := by rw [norm_inv, hnc]
    have h3 : ‖c' + t ^ e i‖ ≤ ‖c'‖ + ‖t ^ e i‖ := norm_add_le _ _
    rw [h, h2] at h3
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr₀
    linarith
  · have w254226 := (w234761 i).2.1 c' w211779
    by_cases hcc : c' = c
    · subst hcc
      refine ⟨rfl, ?_⟩
      rw [← circleMap_sub_center c' r θ, ← h]
      ring
    · exfalso
      have h2 := (hroots c (hb c rfl)).2 c' w254226 hcc
      have h3 : c' - c = circleMap 0 r θ - t ^ e i := by
        rw [← circleMap_sub_center c r θ, ← h]; ring
      have h4 : ‖circleMap 0 r θ - t ^ e i‖ ≤ r + ‖t ^ e i‖ := (norm_sub_le _ _).trans_eq (by rw [hnc])
      rw [← h3] at h4
      linarith

private lemma w833209 {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.w038698 β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ v852754 C) (θ : ℝ) (f : X → ℝ) :
    ∑ᶠ x ∈ C.v288850 (v749107 (v549216 b r θ)), f x = ∑ i with β i = b, ∑ j ∈ Finset.range (e i),
      f (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) := by
  have w745764 := hE
  obtain ⟨w937546, hroots, w234761, huniq⟩ := w745764
  set S : Finset (Σ _ : Fin k, ℕ) :=
    (Finset.univ.filter fun i => β i = b).sigma fun i => Finset.range (e i) with hS
  set s : Fin k → ℕ → ℂ := fun i j => circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i) with hs
  set G : (Σ _ : Fin k, ℕ) → X := fun z => σ z.1 (s z.1 z.2) with w281082
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have w123358 : ∀ i j, s i j ^ e i = circleMap 0 r θ := by
    intro i j
    have he : (e i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (w234761 i).1.ne'
    simp only [hs]
    rw [w010292 (w234761 i).1 hr, mul_div_cancel₀ _ he, mul_comm (2 * π), ← add_comm,
      ← add_comm θ, (periodic_circleMap 0 r).nat_mul j θ]
  have w519676 : ∀ i j, s i j ∈ w940834 (e i) r₀ := by
    intro i j
    refine ⟨fun h0 => circleMap_ne_center (c := 0) (θ := θ) hr.ne' ?_, ?_⟩
    · rw [← w123358 i j, h0, zero_pow (w234761 i).1.ne']
    · rw [← norm_pow, w123358, hnc]; exact hr₀
  have w890221 : ∀ i, β i = b → ∀ t : ℂ, t ^ e i = circleMap 0 r θ → w946858 (β i) (e i) t = v549216 b r θ := by
    intro i hi t ht
    rw [hi]
    rcases b with _ | c
    · simp [w946858, v549216, ht]
    · simp only [w946858, v549216, Option.elim, ht]
      rw [← circleMap_sub_center c r θ]; ring
  have w752278 : r₀⁻¹ < ‖v549216 b r θ‖ ∨ ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖v549216 b r θ - c‖ < r₀ := by
    rcases b with _ | c
    · left
      simp only [v549216, Option.elim, norm_inv, hnc]
      exact inv_strictAnti₀ hr hr₀
    · right
      refine ⟨c, hb c rfl, ?_⟩
      simp only [v549216, Option.elim, circleMap_sub_center, hnc]
      exact hr₀
  have w903681 : ∀ z, z ∈ S ↔ β z.1 = b ∧ z.2 < e z.1 := by
    intro z; simp [hS]
  have hG : ∀ z ∈ S, G z ∈ C.Ω ∧ C.p (G z) 0 = v549216 b r θ := by
    intro z hz
    obtain ⟨hzb, -⟩ := (w903681 z).1 hz
    obtain ⟨h1, h2⟩ := (w234761 z.1).2.2.2 _ (w519676 z.1 z.2)
    exact ⟨h1, h2.trans (w890221 z.1 hzb _ (w123358 _ _))⟩
  have hζ : ∀ i j, s i j = circleMap 0 (r ^ (e i : ℝ)⁻¹) (θ / e i) * Complex.exp (2 * π * Complex.I / e i) ^ j :=
    fun i j => w075856 _ _ _ _
  have hinj : Set.InjOn G S := by
    rintro ⟨i, j⟩ hz ⟨i', j'⟩ hz' w633919
    have hx := hG _ hz
    have hn : r₀⁻¹ < ‖C.p (G ⟨i, j⟩) 0‖ ∨
        ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖C.p (G ⟨i, j⟩) 0 - c‖ < r₀ := by
      rw [hx.2]; exact w752278
    have w708448 := (huniq _ hx.1 hn).unique (y₁ := (i, s i j)) (y₂ := (i', s i' j'))
      ⟨w519676 i j, rfl⟩ ⟨w519676 i' j', w633919.symm⟩
    simp only [Prod.mk.injEq] at w708448
    obtain ⟨rfl, hss⟩ := w708448
    have w610183 : j = j' := by
      have hρ : r ^ (e i : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      rw [hζ, hζ] at hss
      exact (Complex.isPrimitiveRoot_exp (e i) (w234761 i).1.ne').pow_inj ((w903681 _).1 hz).2 ((w903681 _).1 hz').2
        (mul_left_cancel₀ (circleMap_ne_center hρ) hss)
    rw [w610183]
  have w423081 : C.v288850 (v749107 (v549216 b r θ)) = G '' S := by
    ext x
    constructor
    · rintro ⟨w535796, hxp⟩
      have hx0 : C.p x 0 = v549216 b r θ := congrFun hxp 0
      obtain ⟨⟨i, t⟩, ⟨htd, hσ⟩, -⟩ := huniq x w535796 (by rw [hx0]; exact w752278)
      have hep : w946858 (β i) (e i) t = v549216 b r θ := by
        rw [← hx0, ← hσ]; exact ((w234761 i).2.2.2 t htd).2.symm
      obtain ⟨hβ, hte⟩ := w721091 hE hr hr₀ hb θ i t htd hep
      obtain ⟨j, hj, rfl⟩ := w482807 (w234761 i).1 hr θ hte
      exact ⟨⟨i, j⟩, (w903681 _).2 ⟨hβ, hj⟩, hσ⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hG z hz).1, ?_⟩
      show C.p (G z) = v749107 (v549216 b r θ)
      funext y
      rw [Subsingleton.elim y 0]
      exact (hG z hz).2
  rw [w423081, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.sum_sigma]

private lemma w845343 {e : ℕ} (he : 0 < e) (F : ℝ → ℂ → ℝ) (D : ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hhom : ∀ θ v (l : ℝ), 0 ≤ l → F θ (l • v) = l * F θ v)
    (hD : Continuous D) (hper : Function.Periodic D (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, F θ ((e : ℝ) • D (e * θ)) =
      ∑ j ∈ Finset.range e, ∫ θ in (0 : ℝ)..2 * π, F ((θ + 2 * π * j) / e) (D θ) := by
  have w681963 : (e : ℝ) ≠ 0 := by positivity
  set G : ℝ → ℝ := fun φ => F (φ / e) (D φ) with hG
  have w568790 : Continuous G := hF.comp ((continuous_id.div_const _).prodMk hD)
  have h1 : ∀ θ, F θ ((e : ℝ) • D (e * θ)) = e * G (e * θ) := by
    intro θ
    rw [hhom _ _ _ (Nat.cast_nonneg e), hG]
    simp only
    congr 2
    field_simp
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun φ => G φ) w681963,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w681963, one_mul, mul_zero]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := MeasureTheory.volume)
    (a := fun j : ℕ => 2 * π * j) (n := e) (fun j _ => w568790.intervalIntegrable _ _)
  simp only [Nat.cast_zero, mul_zero] at h2
  rw [show (e : ℝ) * (2 * π) = 2 * π * e by ring, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ∀ θ, F ((θ + 2 * π * j) / e) (D θ) = G (θ + 2 * π * j) := by
    intro θ
    rw [hG]
    simp only
    rw [show θ + 2 * π * j = θ + j * (2 * π) by ring, (hper.nat_mul j) θ]
  simp_rw [h3]
  rw [intervalIntegral.integral_comp_add_right G (2 * π * j)]
  congr 1 <;> push_cast <;> ring

private lemma w885215 (b : Option ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (deriv (v549216 b r)) ∧ Function.Periodic (deriv (v549216 b r)) (2 * π) := by
  have hsmooth : ContDiff ℝ 1 (v549216 b r) := by
    cases b with
    | none =>
      exact (contDiff_circleMap 0 r).inv fun θ => by simp [circleMap, hr.ne', Complex.exp_ne_zero]
    | some c => exact contDiff_circleMap c r
  have hper : Function.Periodic (v549216 b r) (2 * π) := by
    intro θ
    cases b <;> simp [v549216, periodic_circleMap _ r θ]
  refine ⟨hsmooth.continuous_deriv le_rfl, fun θ => ?_⟩
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · θ) (funext hper)

theorem w093557 : w254864 := by
  intro X _ C k β e σ r₀ r Φ b hE hr hr₀ hb hΦ hhom
  obtain ⟨w058356, w238492⟩ := w885215 b hr
  have w890221 : ∀ i, Continuous (Function.uncurry fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) := by
    intro i
    obtain ⟨w429416, -, w617200, hσ⟩ := hE.2.2.1 i
    have hmem : ∀ θ, circleMap 0 (r ^ (e i : ℝ)⁻¹) θ ∈ w940834 (e i) r₀ := by
      intro θ
      have hρ : 0 < r ^ (e i : ℝ)⁻¹ := Real.rpow_pos_of_pos hr _
      refine ⟨?_, ?_⟩
      · simp [circleMap, hρ.ne', Complex.exp_ne_zero]
      · rw [norm_circleMap_zero, abs_of_pos hρ, Real.rpow_inv_natCast_pow hr.le w429416.ne']
        exact hr₀
    have hcont : Continuous fun z : ℝ × ℂ => (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) z.1), z.2) :=
      ((w617200.comp_continuous (continuous_circleMap _ _) hmem).comp continuous_fst).prodMk continuous_snd
    exact hΦ.comp_continuous hcont fun z => ⟨(hσ _ (hmem z.1)).1, mem_univ _⟩
  have w220495 : ∀ i (j : ℕ), Continuous fun θ =>
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) (deriv (v549216 b r) θ) := fun i j =>
    (w890221 i).comp (((continuous_id.add continuous_const).div_const _).prodMk w058356)
  unfold w149455
  simp only [w833209 hE hr hr₀ hb]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => w220495 i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w429416 := (hE.2.2.1 i).1
  rw [intervalIntegral.integral_finsetSum fun j _ => (w220495 i j).intervalIntegrable _ _]
  have w990265 : (fun θ => w946858 b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) = fun θ => v549216 b r (e i * θ) :=
    funext (w158297 b w429416 hr)
  simp only [w990265, deriv_comp_mul_left]
  rw [w845343 w429416 (fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) _ (w890221 i)
    (fun θ v l hl => hhom _ v l hl) w058356 w238492]

end w439130.w705092.Order
