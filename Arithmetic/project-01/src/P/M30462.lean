import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.G (w036615 w536022)

namespace w167966

variable {ι : Type} {dep : ι → ℕ}

def w330283 {R : Type} [One R] (u : ι → R) : w536022 dep → R
  | (_, false) => 1
  | (β, true) => u (G.w036615.v153197 β)

theorem w855057 {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : w536022 dep) :
    IsUnit (w330283 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem w743485 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (v608917 p))
    (c : σ → v608917 p) (hc : ∀ α, IsUnit (c α)) (hw : w012146 w) :
    w012146 (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (w080701.w702044 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold w012146
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end w167966

open w167966 in
theorem w790557 : w805781 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => w330283 u α * P.2 (K.w581994 (w536022 dep) α l),
    w743485 _ _ (w855057 hu) (((hR K).1 (w536022 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.v099498 dep y fun α l => w330283 u α * P.2 (K.w581994 (w536022 dep) α l)) =
      Matrix.of fun α l => w330283 u α * P.2 (w346892 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.v099498, w346892, w330283, ← hy]
      ring
    · rfl
  simp only [w130487, w411932, v501792.v749107, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).w515110.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (w855057 hu))

end w439130.w906888.w682013.v992012
