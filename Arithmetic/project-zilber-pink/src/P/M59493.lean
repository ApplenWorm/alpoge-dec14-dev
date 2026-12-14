import P.M42613

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g M : ℕ} {w w' : w541248 g → ℝ} {f f' : w541248 g → ℂ} {n n' a b c : ℤ} {F F' : w541248 g → w300491 g} {v : w541248 g}

namespace v297605

variable (tm : TM)
include tm

theorem v208223 {D H Ψ : w541248 g → w300491 g} (hD : w892880 (-15) 0 (-1) D) (hH : w892880 (-14) (-1) (-1) H) (hΨ : w892880 (-15) 0 0 Ψ) :
    (∀ v ∈ w583508 g, (1 + D v).det ≠ 0) ∧ ∀ i j, w193074 (fun _ => 4) fun v : w541248 g =>
      ((fromBlocks 1 (sym v) 0 1 : v460876 g ℂ) * (fromBlocks 1 0 (H v) 1 : v460876 g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : v460876 g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : v460876 g ℂ)) i j := by
  have N := (w458534 g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : w892880 (-1) 0 0 D) i j
  have A' : w892880 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ o153732 g by linarith
  have τ : w892880 3 0 1 (sym (g := g)) := .v791119 tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : w892880 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, w625279 _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : w892880 (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : w892880 (-10) 0 0 _)
  have U : w892880 (-10) 0 (-1) _ := τ.mul tm hH
  have H' : w892880 (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : w892880 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : w892880 0 0 0 _ := (((τ.mul tm hD.T : w892880 (-4) 0 0 _).v121055 tm (hΨ.le tm) : w892880 (-3) 0 0 _).v121055 tm (U.mul tm σ) :
    w892880 (-2) 0 0 _).add tm ((R.le tm : w892880 (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : w892880 0 0 0 _ := H'.mul tm A'
  have c₄ : w892880 0 0 0 _ := (((hD.T.up' tm).le tm : w892880 (-7) 0 0 _).v121055 tm ((hH.mul tm σ : w892880 (-9) (-1) 0 _).up' tm) :
    w892880 (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ w583508 g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v w573381 S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v w573381))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v w573381 => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v w573381 (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : w300491 g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v w573381 => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v w573381 (_ + _), transpose_add, transpose_one]
    noncomm_ring

end v297605
end w299695.P
