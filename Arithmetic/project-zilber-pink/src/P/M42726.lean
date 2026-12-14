module
public import P.M97227
public import P.M83351
public import P.M76608
public import P.M12579
public import P.M79050

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w558038
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w841760 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {k : w328301} {w554734 w628812 : w036615}
    (hk : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ) (w074345 : ∀ α, w205776 k (W α) = W α)
    (hBX : w554734.Is (fun o α => X (pos α) o)) (w739831 : w628812.Is (fun o α => W α o))
    (w063057 : w628812.w490609 (fun o γ => X γ o))
    (w617189 : w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • w233149 w p X pos t ⊞₂ w554734.top (w.A.res p.1.P)) 
      (w392675 (w.A.res p.1.P) (fun α => w487558 p (W α)) t ⊞₂ w554734.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * w176568 (sc.τ / 4) sc.T) := by
  rw [w499528.w771882 hG hk t]
  have w046396 := w499528.w816260 hG hBX t ht
  have hf : 0 ≤ 2 * w176568 (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (w392675 (w.A.res p.1.P) (fun α => w487558 p (w367733 w X pos W (pos α))) t ⊞₂ w554734.top (w.A.res p.1.P))
          (w392675 (w.A.res p.1.P) (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) t ⊞₂ w554734.top (w.A.res p.1.P)) := by rw [w046396]
    _ ≤ dist (w392675 (w.A.res p.1.P) (fun α => w487558 p (w367733 w X pos W (pos α))) t)
          (w392675 (w.A.res p.1.P) (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) t) + dist (w554734.top (w.A.res p.1.P)) (w554734.top (w.A.res p.1.P)) := w933315 _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * w176568 (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact w499528.w695300 hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * w176568 (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * w176568 (sc.τ / 4) sc.T) := by simp

end w883580.Field.v690086.w993584.w198344.w558038
