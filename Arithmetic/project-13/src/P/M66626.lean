import P.M71744

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F} (w721986 : w419459 (ω := ω) B) (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem w330558 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.w546686 ℓ (w544267 e t) (w842399 w721986 e S) =
        2 * A.w546686 ℓ (v110816 ω t) (w721986.st.e ι S) := by
  classical
  have hV : w777443 ω e ι * w123174 ω e ι = 1 := w157135 ω e
  have hV' : w123174 ω e ι * w777443 ω e ι = 1 := w992837 ω e
  have w774620 : w777443 ω e κ * w123174 ω e κ = 1 := w157135 ω e
  have w049534 : w837720 ℚ (w777443 ω e ι) * w837720 ℚ (w123174 ω e ι) = 1 := by
    rw [← w748890.v146168, hV, w748890.v719688]
  have w774285 : w837720 ℚ (w123174 ω e ι) * w837720 ℚ (w777443 ω e ι) = 1 := by
    rw [← w748890.v146168, hV', w748890.v719688]
  have w990053 : w837720 ℚ (w777443 ω e κ) * w837720 ℚ (w123174 ω e κ) = 1 := by
    rw [← w748890.v146168, w774620, w748890.v719688]
  have hc := w018291 ω e t
  set Z := v746865.w550236 (w721986.st.e ι S) (w721986.st.e ι S)
  have ha := v746865.w084943 ℓ (w544267 e t) (w123174 ω e ι) Z
  have hb := v746865.w084943 ℓ (w123174 ω e κ)
      (Matrix.fromBlocks (v110816 ω t) 0 0 (v110816 ω t)) Z
  rw [v746865.w299091 ℓ hV, add_zero] at ha
  rw [v746865.w299091 ℓ w774620, zero_add] at hb
  have w777486 : v746865.v569334 (w123174 ω e κ)
      (v746865.w373349 (Matrix.fromBlocks (v110816 ω t) 0 0 (v110816 ω t)) Z) = ⊥ := by
    rw [v746865.v569334, v747052.Sub.v751309 w990053, inf_bot_eq]
  rw [w777486, v746865.w422231, (A.pl ℓ).T.w644840 bot_le, add_zero, hc] at hb
  have hka : v746865.v569334 (w544267 e t) (v746865.w373349 (w123174 ω e ι) Z) =
      v746865.w373349 (w123174 ω e ι) (v746865.v569334 (w544267 e t * w123174 ω e ι) Z) := by
    rw [v746865.w373349, v746865.w373349, v747052.Sub.w922803 w774285 w049534, v747052.Sub.w922803 w774285 w049534, v746865.v569334,
        v746865.v569334,
      v747052.Sub.v584414, v747052.Sub.v915491, w748890.v146168, Matrix.mul_assoc, w774285, Matrix.mul_one]
  rw [hka, v746865.w104988 ℓ hV, (A.pl ℓ).T.w644840 le_rfl, add_zero] at ha
  show A.w546686 ℓ (w544267 e t) (v746865.w373349 (w123174 ω e ι) Z) = _
  rw [← ha, hb, v746865.w370578, two_mul]

theorem w224111 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.w546686 ℓ (w499643 (w209440 F) t) (w842399 w721986 e S) = 2 * finrank ℚ F * B.w546686 ℓ t S := by
  have h := w330558 w721986 e ℓ (w837720 (𝓞 F) t) S
  rw [w961837, w255576, ← w721986.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit w721986 e in
theorem w388678 (w857491 : w145946 (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.w901952 ℓ t S =
        A.w546686 ℓ (v110816 ω t) (w857491.st.e ι S) := by
  have hp := (w857491.pow ℓ).rel (B.w199037 ℓ (S.map (v341367 t))) (B.op ℓ t (B.w199037 ℓ S))
  rw [Fintype.card_fin, w857491.w189622, w857491.e_op, w857491.w189622, w857491.st.map,
      w835620.w017457 ω w857491.b_eq] at hp
  exact hp

end w750358

end w439130.w906888
