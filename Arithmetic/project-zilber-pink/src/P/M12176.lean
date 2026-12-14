import P.M96865
import P.M42386

noncomputable section
namespace w439130.v262029.v819083.w891367
open MvPolynomial NumberField Module w439130.V w439130.V.v817492
open Fintype (card)

namespace w673661

theorem w751440 {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 2 * Real.exp (m * B)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∑ j, a j * b j‖ ≤ (2 * N * Real.exp B) ^ m := by
  have h1 : ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc ∑ j, ‖a j * b j‖ ≤ ∑ _j : Fin N, 2 * Real.exp (m * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖a j‖ * ‖b j‖ ≤ (2 * Real.exp (m * B)) * 1 :=
                mul_le_mul (ha j) (hb j) (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (m * B) := mul_one _
      _ = N * (2 * Real.exp (m * B)) := by simp
  have h2 : (2 * N : ℝ) ≤ (2 * N) ^ m := le_self_pow₀ (by norm_cast; omega) hm
  calc ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := h1
    _ = (2 * N) * Real.exp B ^ m := by rw [Real.exp_nat_mul]; ring
    _ ≤ (2 * N) ^ m * Real.exp B ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * N * Real.exp B) ^ m := (mul_pow _ _ _).symm

end w673661

open w673661 in
theorem w792108 : w673661 := by
  intro w335059 w214820 w674138 w926984 F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ w741417 D ω hW hN hy hq hD w215061 hω
    w510444 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have w452183 : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have w701335 := w382503.w036655 𝒮 (algebraMap F E) hreg
  have w888575 : 𝒮.w679957 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) w701335 b).1
  refine ⟨w452183 ▸ (w335059 F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) w888575, fun I v hI w573381 l => ?_⟩
  rw [w452183] at w573381 ⊢
  have hIE : 𝒮.v015178 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [w382503.w245046]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := w382503.w079990 𝒮 hIE (z b)
  have w127870 : ∀ l', 𝒮.w481404 c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.w481404 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(w335059 F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := w382503.w440096 𝒮 hI (π ∘ z b)
    (fun j => by rw [w127870, hu j, map_zero]) w573381
  rw [← hvu, w127870, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.w481404 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := w214820 F γ σ E s r n N 𝒮 ρ c B y z q t₀ w741417 D hW hN hy hq hD w215061 t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => w674138 F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine w926984 F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, w510444 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine w751440 hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end w439130.v262029.v819083.w891367
