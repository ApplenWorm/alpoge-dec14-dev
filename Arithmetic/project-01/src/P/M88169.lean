import P.M09817
import P.M59134

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w700674

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem w451395 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    w202788 κ top bot (a + b) = w202788 κ top bot a + w202788 κ top bot b := by
  unfold w202788
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [w075803.v296260, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem w394187 {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n} {κ : ℝ} {ζ : w745122 W n}
    (hR : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → w131897 → ZMod (p ^ n)} {w : Matrix σ A (v608917 p)} (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    w530770 (ξ Z w a) (ξ Z w (b₁ + b₂)) = w530770 (ξ Z w a) (ξ Z w b₁) + w530770 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ w512847 hw, hR.gram Z w a _ w512847 hw, hR.gram Z w a _ w512847 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem w360990 {W : w080701.w630197 p} {n : ℕ} {ξ : w672285 W n} {κ : ℝ} {ζ : w745122 W n}
    (hR : w970193 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → w131897 → ZMod (p ^ n)} {w : Matrix σ A (v608917 p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : v608917 p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M}
    (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : w253808 ξ κ Z w top bot N s a b₁ c₁) (h₂ : w253808 ξ κ Z w top bot N s a b₂ c₂) :
    w530770 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * w075803.v376252 σ n κ x y * b₂ y := by
  have hlim := (w904492.w628217.w784594 c₁ c₂).comp
    (OnePoint.coe_injective (X := w080701.w702044 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.w630204, h₂.w630204] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ w512847 (w471886.w698487 hinj _ hw)).symm

end w700674

theorem w835088 : w700674 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ w512847 hw hinj hN h₁ h₂
  have hfr : ∀ x, w012146 (w771942 top bot x w) := fun x => w471886.w698487 hinj x hw
  have hip := w700674.w360990 hR w512847 hw hinj h₁ h₂
  have w046396 : ∀ t x, c₁.v892529 t = ξ Z (w771942 top bot x w) b₁ → c₂.v892529 t = ξ Z (w771942 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).v892529 t = ξ Z (w771942 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [w904492.w628217.w649441 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ w512847 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ w512847 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, w046396 _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.w630204, h₂.w630204] with t e₁ e₂ using w046396 _ _ e₁ e₂
  · have w167635 : Function.Injective fun v => w910115 (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M,
        w904492.w628217.w943908 (Finset.univ.map ⟨_, w167635⟩)
          (Function.extend (fun v => w910115 (N v : ZMod p))
            (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) fun _ => 0) c =
        ∑ v, c.v748064 (w910115 (N v : ZMod p)) (ξ Z (w771942 top bot (N v : v608917 p) w) a) - c.v201174 := by
      intro c
      rw [w904492.w628217.w943908, Finset.sum_map]
      refine congrArg (· - c.v201174) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => w904492.w628217.v748064 _ y c) (w167635.extend_apply _ (fun _ => 0) v)
    have hsup := w904492.w628217.w661804 (Finset.univ.map ⟨_, w167635⟩)
      (Function.extend (fun v => w910115 (N v : ZMod p))
        (fun v => ξ Z (w771942 top bot (N v : v608917 p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [w700674.w451395, Finset.sum_congr rfl fun v _ => w700674.w394187 hR w512847 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end w439130.w906888.w565755.w569116
