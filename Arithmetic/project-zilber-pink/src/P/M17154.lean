module
public import P.M51399

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w011189
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}

theorem w412318 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p) (m : 𝓞 L) (w118301 : D.w696289.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.w696289.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : w131897 → 𝓞 L) (w846249 : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : v780494 (fun o => V₀ o ≠ D.w696289.V none o) ≤ sc.τ / 4)
    (h₁ : v780494 (fun o => V₁ o ≠ D.w696289.V none o + m * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x)
    (hx' : w.w937997 sc D.w696289.a (fun α => α.elim V₁ fun γ => w.w623945 1 (D.w696289.U γ)) x') :
    dist (w.w420401 p x') (w.w420401 p x) ≤ 2 * D.w165681 := by
  have hz : p.1.ι (D.w696289.τ • m) = p.1.ι (D.w696289.τ • D.ul D.c₀) := by
    rw [hm0, D.w486850, _root_.smul_zero, map_zero]
  have w333658 : p.1.ι (D.w696289.τ • (0 : 𝓞 L)) = p.1.ι (D.w696289.τ • D.ul D.c₀) := by
    rw [D.w486850]
  have hum : ∀ v', D.w696289.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.w937919 v' (h ▸ w118301)
  have hu0 : ∀ v', D.w696289.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.w802241 v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have w767044 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.w413964 m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.w413964 0 hu0 w767044 D.c₀ w333658 V₀ w846249 (by simpa using h₀) x hx
  calc dist (w.w420401 p x') (w.w420401 p x)
      ≤ dist (D.v932159.v892529 (D.v749107 D.c₀)) (w.w420401 p x') + dist (D.v932159.v892529 (D.v749107 D.c₀)) (w.w420401 p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.w165681 + D.w165681 := add_le_add e₁ e₀
    _ = 2 * D.w165681 := by ring

end w883580.Field.v690086.w993584.w011189
