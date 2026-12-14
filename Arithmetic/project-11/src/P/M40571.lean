import P.M04338
import P.M85350

noncomputable section
namespace w403962.w820376.w057328
open w439130 NumberField Module
open w439130.v896959 (w168457 w627752)

private theorem w211048 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem w766400 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (w211048 hG _)

private theorem w588037 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact w766400 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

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

theorem w627152.w494228 : w426908 w003258.w973198 := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := w747217 _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ w627752 F := zero_le_one.trans (w487073.v801307.w421693 (F := F))
  have h1 := w125955 (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast w588037 h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end w403962.w820376.w057328
