import P.M25068


open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888

namespace w894073
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w592853 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : w816164 M}
    (hC : w560912.w469112 (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.w807418 else N₁.w807418))
    {y : M.F} (hk : w560912.w746031 (N₁.up ⊞₂ N₂.up) (N₁.w807418 ⊞₂ N₂.w807418) y) {c : ℝ} (hF : N₁.v286093 p D c y) (t : Kˣ) :
    w623087 (w287216 (N₁.tor p D t⁻¹) • y) (w287216 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.w957648
  have H₁ : w509382 C fun q => q false :=
    ⟨measurable_pi_apply _, w960171.w095080 C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : w509382 C fun q => q true :=
    ⟨measurable_pi_apply _, w960171.w095080 C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : w094551 H₁ = N₁ := w631184 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : w094551 H₂ = N₂ := w631184 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (w094551 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.w499190 _ = C.w499190 _ ⊞₂ C.w499190 _
    rw [← C.w246466]
    exact congrArg C.w499190 eL
  have w807418 : (w094551 (H₁.add H₂)).w807418 = N₁.w807418 ⊞₂ N₂.w807418 := by
    rw [← e₁, ← e₂]
    show C.w499190 _ = C.w499190 _ ⊞₂ C.w499190 _
    rw [← C.w246466, ← neg_add]
    exact congrArg (fun f => C.w499190 (-f)) eL
  have w990904 : (w094551 (H₁.add H₂)).w746031 y := by
    show w560912.w746031 _ _ y
    rw [up, w807418]
    exact hk
  have F₀ : (w094551 (H₁.add H₂)).v286093 p D 0 y := w816164.v286093.w574338 w990904
  have F₁ : (w094551 H₁).v286093 p D c y := e₁ ▸ hF
  have F₂ : (w094551 H₂).v286093 p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := w796761 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [w668163 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : w287216 ((w094551 (H₁.add H₂)).tor p D t) • y = y :=
    w963078 fun a => by rw [w816164.w808315]; exact w816164.w522434 (w990904 a) _
  have w305471 := w950161 H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at w305471
  have := w305471.symm.smul (w287216 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end w894073
end w439130.w906888.w565755
