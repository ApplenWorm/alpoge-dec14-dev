import P.M78409
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
section w785992
variable {K : Type} [Field K] (v : Val K)
end w785992
section w382098
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end w382098
section w566036
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)} (R : w288919 L T) (v : Val K)
end w566036
section w086940
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K]
end w086940
section w806851
variable {n n' : ℕ} {L : w148367 n} {L' : w148367 n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (w295602 n K)}
  (R : w288919 L T) (v : Val K)
end w806851
theorem w742424 [w399838.T.Sc] : w581521.w608183.T.w641763 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, w594483⟩, ⟨hps, w721173, -⟩, ⟨hbe, w729057, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := w721173
  obtain ⟨hT, -, -⟩ := hsl'
  have w422160 := hps
  obtain ⟨w387345, -, -, -, -⟩ := w422160
  have w480449 := w387345
  obtain ⟨he, -, w900903, -, -⟩ := w480449
  obtain ⟨hb, -⟩ := w482922 v ok
  have w055743 : (0 : ℝ) ≤ b := by linarith
  refine ⟨w307178 R v w594483 (by omega) hps w721173 w729057 hgd,
    w307178 R v ok (by omega) ⟨w387345, w387345, he, rfl, fun a => ?_⟩ w721173 hbe ?_, ?_⟩
  · exact (w900903 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show v080436 v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← w534836 R he hT j y]
    exact w779333.v821038 (hπ j) hy w055743 hs
  · intro a ha hz
    exact w382491 v (w294468 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end w581521.w608183
