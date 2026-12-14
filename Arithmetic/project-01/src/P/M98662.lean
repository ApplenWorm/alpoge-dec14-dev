import Mathlib
import P.M11339
import P.M16718
import P.M54433
import P.M88524
import P.M26999
import P.M78620
import P.M61465
import P.M11891
import P.M04292
import P.M19557
import P.M67952

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w112753

open Metric

set_option maxHeartbeats 400000 in
theorem w251627 (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (w065344 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball w065344 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball w065344 (v384309 μ κ * ρ), w214664 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball w065344 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 c r η (ball w065344 (v384309 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have w732630 := w815583 μ
  have hσ2 := w905467 μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set w065886 : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set w176945 : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set w708367 : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set w828684 : ℝ := 100 / sig μ ^ 2 with w307765
  have w606393 : 1 ≤ w065886 := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have w293525 : 0 ≤ w176945 := by positivity
  have w807650 : 0 ≤ w708367 := by positivity
  have w704831 : 0 ≤ w828684 := by positivity
  refine ⟨w065886 * (1 + w176945 + w708367 * w828684), ?_⟩
  intro ι _ J _ c w065344 ρ r η hp hm hρ w023342 hnz hr w807921 hη w932457
  have hθ : 0 < v384309 μ κ := w341088 μ κ hκ
  have w663229 : v384309 μ κ ≤ 1 / (16 * κ) := w064146 μ κ hκ
  have w212041 : v384309 μ κ ≤ 1 / 16 := w663229.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := v384309 μ κ with w606571
  have hX := w005521 hη w932457
  have hR := w184517 hr w807921
  set X := Real.log (1 / η) with w836095
  set w678882 := r⁻¹ ^ 2 with w043364
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball w065344 (3 * ρ), c a z α = 0
  have w187731 : ∀ a α, P a α → ∀ ζ ∈ ball w065344 (θ * ρ), w214664 μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (w023342 a α).resolve_left h
  have w579418 : ∀ a α, ¬ P a α → ∀ z ∈ ball w065344 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have w604305 : ball w065344 (θ * ρ) ⊆ ball w065344 (3 * ρ) := ball_subset_ball (by nlinarith)
  have w904032 : ball w065344 (θ * ρ / 2) ⊆ ball w065344 (θ * ρ) := ball_subset_ball (by nlinarith)
  have w030438 : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨w280036, w362308, w619237, w659849, w822317⟩ := w557504 c P μ κ ρ w065344 hρ
    (fun a α h => w187731 a α h w065344 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have w250301 : (w280036.card : ℝ) ≤ w065886 := by
    refine w659849.trans ?_
    rw [hZc]
    nlinarith
  have w713276 : w280036.Nonempty := ⟨w065344, w362308⟩
  choose w305471 w845405 w862813 using fun u : ℂ => w280036.exists_min_image (fun z => ‖u - z‖) w713276
  have w223204 : ∀ u ∈ ball w065344 (θ * ρ / 2), u ∉ w280036 →
      0 < ‖u - w305471 u‖ ∧ ‖u - w305471 u‖ < θ * ρ / 2 := by
    intro u hu w512847
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => w512847 (h ▸ w845405 u)), ?_⟩
    refine lt_of_le_of_lt (w862813 u w065344 w362308) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have w688367 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have w831488 : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have w945698 : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let w128421 : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖w282343 (c a) (P a) l ζ‖
  let w161820 : ℂ → Prop := fun u => ∀ a, w767388 (w128421 (w305471 u) a) Nf L (Real.log ‖u - w305471 u‖)
  let Flat : Set ℂ := {u | u ∈ ball w065344 (θ * ρ / 2) ∧ u ∉ w280036 ∧ 4 * κ * ‖u - w305471 u‖ ≤ η * ρ ∧ w161820 u}
  let Shell : Set ℂ :=
    {u | u ∈ ball w065344 (θ * ρ / 2) ∧ u ∉ w280036 ∧ ¬ (4 * κ * ‖u - w305471 u‖ ≤ η * ρ ∧ w161820 u)}
  have hcov : ball w065344 (θ * ρ / 2) ⊆ ((↑w280036 : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases w512847 : u ∈ w280036
    · exact Or.inl (Or.inl w512847)
    by_cases hF : 4 * κ * ‖u - w305471 u‖ ≤ η * ρ ∧ w161820 u
    · exact Or.inl (Or.inr ⟨hu, w512847, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, w512847, hF⟩
  have w519884 : w310941 c r η (↑w280036 : Set ℂ) w065886 := by
    refine w075893 c r η (K := w280036) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact w250301
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : w767388 (w128421 (w305471 u) a) Nf L (Real.log ‖u - w305471 u‖) then Classical.choose h else 0
  have w947021 : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - w305471 u) ^ (kf u a : ℕ) • w282343 (c a) (P a) (kf u a) (w305471 u)‖ ≤
        η * (‖w282343 (c a) (P a) (kf u a) (w305471 u)‖ * ‖u - w305471 u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖w282343 (c a) (P a) (kf u a) (w305471 u)‖ := by
    rintro u ⟨hu, w512847, w916435, hG⟩ a
    obtain ⟨w579870, w644369⟩ := w223204 u hu w512847
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖w282343 (c a) (P a) l (w305471 u)‖ * ‖u - w305471 u‖ ^ (l : ℕ) ≤
          ‖w282343 (c a) (P a) (kf u a) (w305471 u)‖ * ‖u - w305471 u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [w128421, Nf, w664910 _ w579870] at this
      exact this
    have w752278 := w619237 _ (w845405 u)
    have w672488 : ‖u - w305471 u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨w304206 (c a) (P a) μ κ ρ L η (w305471 u) u (kf u a) hρ hη w831488 hLμ w579870 w672488 w916435 hκ
      (fun α hP => w187731 a α hP (w305471 u) w752278)
      (fun α hP => w579418 a α hP u (w604305 (w904032 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := w030438 a
    obtain ⟨-, -, w702372, w308160, w183632, -⟩ := w187731 a α hP (w305471 u) w752278
    have w404670 : 0 < ‖w282343 (c a) (P a) w702372 (w305471 u)‖ := by
      refine norm_pos_iff.2 fun h => w183632 ?_
      rw [← w477462 (c a) (P a) w702372 (w305471 u) α hP, h]
      rfl
    by_cases hlk : (⟨w702372, Nat.lt_succ_of_le w308160⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact w404670
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖w282343 (c a) (P a) w702372 (w305471 u)‖ * ‖u - w305471 u‖ ^ w702372 := by positivity
      by_contra hT
      have : ‖w282343 (c a) (P a) (kf u a) (w305471 u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : w310941 c r η Flat (w065886 * w176945 * 1) := by
    refine w324747 c r η Flat (fun u => (w305471 u, kf u)) (w280036 ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨w845405 u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul w250301 _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply w047408
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (w305471 u, kf u) = (ζ, k)} with he | ⟨u1, hu1, w792047⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at w792047
    let T : ∀ a, J a → ℂ := fun a => w282343 (c a) (P a) (k a) ζ
    have w735590 : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (w947021 u1 hu1 a).2
      rw [w792047.1, w792047.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w735590 a),
        inv_mul_cancel₀ (w735590 a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w735590 a),
        inv_mul_cancel₀ (w735590 a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (w947021 u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨w579870, -⟩ := w223204 u huF.1 huF.2.1
      rw [huf.1] at w579870
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 w579870)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (w735590 a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (w735590 a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos w579870 _) (w735590 a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose w481399 w362383 using fun (ζ : ℂ) (a : ι) =>
    w300230 (Fin (μ + 1)) (w128421 ζ a) Nf L (fun i => norm_nonneg _) w945698 (by linarith)
  obtain ⟨w648101, hI0, w166948⟩ := w804458 (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) w203211
  choose w724743 w260200 w065554 using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    w804458 (Real.log 2) (w481399 ζ x.1 x.2 - Real.log L) (w481399 ζ x.1 x.2 + Real.log L) w203211
  let w344865 : ℂ → Finset ℤ := fun ζ => w648101 ∪ Finset.univ.biUnion (w724743 ζ)
  have w127833 : ∀ ζ, ((w344865 ζ).card : ℝ) ≤ w708367 * X := by
    intro ζ
    have hA := w943974 θ κ ρ η hκ hθ w663229 hρ hη hX
    have hB : ∀ x, ((w724743 ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (w260200 ζ x).trans (w183476 μ η L _ hη w831488 hL hX)
    have h := w370246 w648101 (w724743 ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have w376869 : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have w004267 := mul_le_mul_of_nonneg_right hcard w376869
    show ((w648101 ∪ Finset.univ.biUnion (w724743 ζ)).card : ℝ) ≤ w708367 * X
    rw [hBc]
    nlinarith
  let w427920 : ℂ → ℂ × ℤ := fun u => (w305471 u, ⌊Real.log ‖u - w305471 u‖ / Real.log 2⌋)
  have cS : w310941 c r η Shell (w065886 * (w708367 * X) * (100 / sig μ ^ 2 * w678882)) := by
    refine w324747 c r η Shell w427920 (w280036.biUnion fun ζ => (w344865 ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, w512847, hnot⟩
      obtain ⟨w579870, w644369⟩ := w223204 u hu w512847
      refine Finset.mem_biUnion.2 ⟨w305471 u, w845405 u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - w305471 u‖ ≤ η * ρ
      · have hG : ¬ w161820 u := fun hG => hnot ⟨hA, hG⟩
        simp only [w161820, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := w362383 (w305471 u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          w065554 (w305471 u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have w336326 : 0 < κ := by linarith
        refine Finset.mem_union_left _ (w166948 _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log w579870 w644369.le
    · have h1 : (w280036.biUnion fun ζ => (w344865 ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ w280036, (w344865 ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((w280036.biUnion fun ζ => (w344865 ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ w280036, ((w344865 ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => w127833 ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right w250301 (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine w879117 c P μ κ ρ r η (Real.exp (ν * Real.log 2)) w065344 ζ w280036 w305471 _ hρ hθ w212041 hr
        w807921 hη (Real.exp_pos _) w187731 w579418 w030438 w822317 w862813 ?_
      rintro u ⟨⟨hu, w512847, -⟩, huf⟩
      simp only [w427920, Prod.mk.injEq] at huf
      obtain ⟨w579870, w644369⟩ := w223204 u hu w512847
      have h1 := Int.floor_le (Real.log ‖u - w305471 u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - w305471 u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 w579870 w644369
      rw [le_div_iff₀ w203211] at h1
      rw [div_lt_iff₀ w203211] at h2
      refine ⟨hu, huf.1, ?_, ?_, w644369⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log w579870
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log w579870).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have w264725 := w407454 c r η (w407454 c r η w519884 cF) cS
  refine w804660 c r η w264725 hcov ?_
  have w365658 : 1 ≤ w678882 * X := by nlinarith
  have e1 : w065886 + w065886 * w176945 * 1 + w065886 * (w708367 * X) * (100 / sig μ ^ 2 * w678882) =
      w065886 * (1 + w176945) + w065886 * w708367 * w828684 * (w678882 * X) := by
    rw [w307765]
    ring
  rw [e1]
  have h1 : w065886 * (1 + w176945) ≤ w065886 * (1 + w176945) * (w678882 * X) :=
    le_mul_of_one_le_right (by positivity) w365658
  calc _ ≤ w065886 * (1 + w176945) * (w678882 * X) + w065886 * w708367 * w828684 * (w678882 * X) := by linarith
    _ = w065886 * (1 + w176945 + w708367 * w828684) * w678882 * X := by ring

end w099071.A.w112753

namespace w099071.A

open Metric w099071.A.w112753

theorem w259420 : w099071.A.w456837 := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact w251627 μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c w065344 ρ r η hp hm hρ w023342 hnz hr w807921 hη w932457
  have hX := w005521 hη w932457
  have hR := w184517 hr w807921
  by_cases hθ : 0 < v384309 μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases w023342 a α with h | h
      · exact hc (h z hz)
      · exact hκ (h w065344 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have w005232 : v943885 c r η (ball w065344 (v384309 μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine w804660 c r η (w047408 c r η (Or.inl w005232)) le_rfl ?_
    nlinarith
  · have he : ball w065344 (v384309 μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have w425588 := not_lt.1 hθ
      nlinarith
    rw [he]
    refine w804660 c r η (w855248 c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end w099071.A
