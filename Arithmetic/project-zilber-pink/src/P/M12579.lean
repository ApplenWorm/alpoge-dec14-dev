module

public import P.M76608
public import P.M21587
public import P.M52545

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w499528
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w477839 {K : Type} [Field K] {W : w058570 K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w765001 {K : Type} [Field K] {W : w058570 K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w477839 _ _ _

private theorem w389802 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : v921748 L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := w888826.w174603 K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem w695300 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (w392675 (w.A.res p.1.P) (fun α => w487558 p (w367733 w X pos W (pos α))) t)
      (w392675 (w.A.res p.1.P) (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * w176568 (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, w990578⟩ := w389802 K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have w463900 : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans w990578
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w251178 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one w404670]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith [sc.w487912]
    linarith [sc.w174030, sc.w487912]
  have hτ1 : sc.τ ≤ 1 := sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le w404670.le) w251178)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.w650407.1
  have w990265 : ∀ {Δ : Type} (Z : w131897 → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z w512847 => hV.w966344 fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact w512847 o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold w392675
  refine (w765001 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [w903466.v039638]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : w131897 → p.1.ι.range := fun o => ⟨w487558 p (w367733 w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : w131897 → p.1.ι.range := fun o => ⟨w487558 p (X (pos α)) o + w487558 p (W α) o,
    ⟨w.w623945 1 (X (pos α)) o + w.w623945 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : w851296 (w.A.res p.1.P) (w487558 p (w367733 w X pos W (pos α))) = w851296 (w.A.res p.1.P) Z₁ :=
    w715882 (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : w851296 (w.A.res p.1.P) (fun o => w487558 p (X (pos α)) o + w487558 p (W α) o) = w851296 (w.A.res p.1.P) Z₂ :=
    w715882 (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : v780494 (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => w487558 p (w367733 w X pos W (pos α)) o ≠ w487558 p (X (pos α)) o + w487558 p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact w458878 hG α
  refine w545772 _ (w990265 Z₁ fun o o' hX hW => ?_) (w990265 Z₂ fun o o' hX hW => ?_) hpr hτ2 w463900
  · have hs : w367733 w X pos W (pos α) o = w367733 w X pos W (pos α) o' := by
      unfold w367733
      split
      · simp only [w178017.w425505, w178017.w623945, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, w487558, w178017.w623945, hs]
  · apply Subtype.ext
    simp only [Z₂, w487558, w178017.w623945, hX, hW]

end w883580.Field.v690086.w993584.w198344.w499528
