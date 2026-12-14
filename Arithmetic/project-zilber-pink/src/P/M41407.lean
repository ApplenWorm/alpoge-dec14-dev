module
public import P.M73515
public import P.M34793
public import P.M42726
public import P.M98301

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w994902 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {k : w328301} {w554734 w628812 : w036615}
    (hk : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ) (w074345 : ∀ α, w205776 k (W α) = W α)
    (hBX : w554734.Is (fun o α => X (pos α) o)) (w739831 : w628812.Is (fun o α => W α o))
    (w063057 : w628812.w490609 (fun o γ => X γ o))
    (w617189 : w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • w628812.top (w.A.res p.1.P) = w628812.top (w.A.res p.1.P) ∧
    ∃ w841399 C : (w.A.res p.1.P).M.F, w747547 w p W C ∧ w841399 ⊞₂ C = w628812.top (w.A.res p.1.P) ∧
      w225675 (w628812.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        w530770 (w628812.top (w.A.res p.1.P)) C ∧
      w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) w841399 ∧ w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) (w628812.top (w.A.res p.1.P)) ∧
      dist (k • w233149 w p X pos t ⊞₂ w554734.top (w.A.res p.1.P)) (w841399 ⊞₂ w554734.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * w176568 (sc.τ / 4) sc.T) ∧
      0 ≤ w530770 (w628812.top (w.A.res p.1.P)) (w233149 w p X pos t) := by
  have hWr : w628812.top (w.A.res p.1.P) = w851296 (w.A.res p.1.P) (fun o α => W α o) := by
    unfold w036615.top w851296
    rw [show Setoid.ker (fun o α => W α o) = w628812.v910903 from w739831]
  obtain ⟨C, hC, w046396, w254702⟩ := w558038.w025811 hG hk w074345 hBX w739831 w063057 w617189 t ht
  obtain ⟨h₁, h₂⟩ := w558038.w005931 hG hk w074345 hBX w739831 w063057 w617189 t ht
  refine ⟨?_, _, C, hC, w046396, w254702, h₁, h₂, w558038.w841760 hG hk w074345 hBX w739831 w063057 w617189 t ht,
    w558038.w158138 hG hk w074345 hBX w739831 w063057 w617189 t ht⟩
  rw [hWr, w700113 k w739831.v807956]
  congr 1
  funext o α
  exact congrFun (w074345 α) o

end w883580.Field.v690086.w993584.w198344
