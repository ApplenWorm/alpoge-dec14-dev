import P.M04338
import P.M38008
import P.M83430
import P.M85350

noncomputable section
namespace w403962.w820376.w057328
open w439130 NumberField Module
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w747217 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      w168457 y ≤ w439130.v023688 m + (2 * (d : ℝ) * (w693281.w153122 d : ℝ) + d) * w627752
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := w487073.v801307.w661453 F d hd
  have hD : 1 ≤ w627752 F := w487073.v801307.w421693
  have hK : w168457 θ ≤ (w693281.w153122 d : ℝ) * w627752 F := hT.w231143
  have hΔ : w439130.v023688 Δ ≤ (w693281.w153122 d : ℝ) * w627752 F := hT.w977616
  have w892405 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.w026292 x, e2, hy]
    ring
  have w647932 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := w525494.w196034 y _ w647932
  rw [hd, w525494.w337652] at h1
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      w168457 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ w439130.v023688 Δ + w439130.v023688 m + d * w168457 θ := by
    intro a _
    have r1 := w487073.v801307.w102211 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : w439130.v023688 (co x a % (Δ * m)) ≤ w439130.v023688 (Δ * m) := by
      apply w487073.v801307.w089074
      have hn := Int.emod_nonneg (co x a) w892405
      have hl := Int.emod_lt (co x a) w892405
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have w080042 := w487073.v801307.w291279 Δ m
    have w773159 := w525494.w200685 θ a
    have w126696 : (a : ℝ) * w168457 θ ≤ d * w168457 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (w487073.v801307.w779849 θ)
    linarith
  have hB : 0 ≤ w439130.v023688 Δ + w439130.v023688 m + d * w168457 θ := by
    have := w487073.v801307.w796135 Δ; have := w487073.v801307.w796135 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (w487073.v801307.w779849 θ)
    linarith
  have h2 := w487073.v801307.w119883 Finset.univ _ hB w220495
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have w110546 : ((d : ℝ) - 1) * w439130.v023688 Δ ≤ d * w439130.v023688 Δ := by nlinarith [w487073.v801307.w796135 Δ]
  have w041014 : (d : ℝ) * w439130.v023688 Δ ≤ d * ((w693281.w153122 d : ℝ) * w627752 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have w644369 : (d : ℝ) * w168457 θ ≤ d * ((w693281.w153122 d : ℝ) * w627752 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have w811978 : (d : ℝ) ≤ d * w627752 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem w125955 (d : ℕ) :
    2 * (d : ℝ) * (w693281.w153122 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [w693281.w153122]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem w081672 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w168457 y ≤ w439130.v023688 m + 81 * ((d : ℝ) + 1) ^ 4 * w627752 F := by
  obtain ⟨y, hy, hle⟩ := w747217 d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ w627752 F := zero_le_one.trans (w487073.v801307.w421693 (F := F))
  gcongr
  exact w125955 d

private theorem w105285 (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem w718078 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, w350180⟩, w571671⟩ := h
  have w759487 : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := w350180 x
  have w354342 : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) w354342
    _ ≤ G b := w350180 b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le w759487 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := w571671 b

theorem w627152.w056466 : w426908 w003258.w583528 := by
  intro a G G' w424931 ζ φ _ _ d A g C hg w376090
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (w105285 g).trans (w718078 w424931 g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have w939040 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w429106 : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg w939040 2, pow_nonneg w939040 3, pow_nonneg w939040 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans w429106
  refine w003258.w350449 w487073.v801307.w396418
    w487073.v801307.w579926 d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) +
        1) ^ 4)
    (w081672 d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (w376090.trans w429106) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have w375690 : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end w403962.w820376.w057328
