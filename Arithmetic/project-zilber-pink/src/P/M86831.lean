module
public import P.M81003
public import P.M29985
public import P.M32126

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w183661
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)

theorem w824738 {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    w530770 (D.w173384 γ fun ω => e₁ ω + c * e₂ ω) (D.w173384 γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := w827800.w057376 D he
  have h := w714229.w133424 B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem w418397 {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂)) (c : ZMod p) :
    w369767 (v908891 (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.w153800 fun x => c * x

theorem w855839 {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂)) (c : ZMod p)
    {γ γ' w570956 : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') (w631562 : w485894 p w570956) :
    w530770 (D.w173384 γ fun ω => e₁ ω + c * e₂ ω)
             ((D.w173384 γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.w173384 w570956 e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := w418397 he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.w224264
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem w570956 1 w631562
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.w360990 hγ hγ' hu.v206528, w824738 D he c hγ w631562, add_zero]

theorem w815179 {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂)) (c : ZMod p)
    {γ' w570956 : ℝ → ℝ≥0} (hγ' : w485894 p γ') (w631562 : w485894 p w570956) :
    w225675 ((D.w173384 γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.w173384 w570956 e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (w570956 μ : ℝ) ^ 2 ∂D.m := by
  have hu := w418397 he c
  rw [w909958, ← w206583, ← w206583, D.w360990 hγ' hγ' hu.v206528, D.w360990 w631562 w631562 hu.snd,
    w824738 D he c hγ' w631562]
  simp only [sq, mul_zero, add_zero]

end w883580.w183661
