module
public import P.M97227
public import P.M34458
public import P.M28274
public import P.M98724
public import P.M33384
public import P.M28661
public import P.M88747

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

theorem w943535 {K : Type} [Field K] {W : w058570 K} {Ξ w264715 : W.M.F} (w943557 : w560912.w880964 Ξ w264715)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, w560912.w746031 Ξ w264715 (u i)) :
    w560912.w746031 Ξ w264715 (w381257 s u) := by
  apply w560912.w880964.w943628 w943557
  have h₁ := w667358 Ξ s u
  have h₂ := w667358 w264715 s u
  have h₀ : ∑ i ∈ s, (w530770 Ξ (u i) + w530770 w264715 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [w044525 Ξ, w044525 w264715]; exact w560912.w880964.v477196 w943557 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [w044525 (w381257 s u) Ξ, w044525 (w381257 s u) w264715]
  linarith

theorem w185431 {B : w036615} {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : B.w490609 Z)
    (hf : w704569 Z' Z) : B.w490609 Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem w890755 {w : w178017 L} (p : v921748 L) {B : w036615} {Γ Δ : Type} {Y : w131897 → Δ} (w166854 : B.Is Y)
    {Z : w131897 → Γ} (w512847 : B.w490609 Z) :
    w560912.w746031 (B.top (w.A.res p.1.P)) (B.v480196 (w.A.res p.1.P)) (w851296 (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.tov166225.w175832
  have w339905 : w560912.w880964 (B.top w.W) (B.v480196 w.W) := w979953 w.tov166225 B
  have hy : w560912.w746031 (B.top w.W) (B.v480196 w.W) (w851296 w.W Z) :=
    (w708877 w.tov166225 B (w386961 w512847.1) (v050344.v187697 (w866599 w512847.1) w512847)).1
  have htop : B.top w.W = w851296 w.W Y := by
    have hB' : Setoid.ker Y = B.v910903 := w166854
    unfold w851296 w036615.top
    rw [hB']
  have hu : w950391 w.tov166225 (B.top w.W) := by
    rw [htop]
    exact w690848 w166854.v807956
  have hu' : w950391 w.tov166225 (B.v480196 w.W) := w242078 B
  have hr : w560912.w880964 (w.w420401 p (B.top w.W)) (w.w420401 p (B.v480196 w.W)) := by
    simpa only [one_smul] using w122012 w.tov166225 p B 1
  have hk := (w965826 w.tov166225 p hu hu' w339905 w339905 hy hr).1
  rwa [w459508 w.tov166225 p B, w516407 w.tov166225 p B, w405871 w.tov166225 p w512847.1] at hk

theorem w005931 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {k : w328301} {w554734 w628812 : w036615}
    (hk : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ) (w074345 : ∀ α, w205776 k (W α) = W α)
    (hBX : w554734.Is (fun o α => X (pos α) o)) (w739831 : w628812.Is (fun o α => W α o))
    (w063057 : w628812.w490609 (fun o γ => X γ o))
    (w617189 : w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) (w392675 (w.A.res p.1.P) (fun α => w487558 p (W α)) t) ∧
      w560912.w746031 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) (w628812.top (w.A.res p.1.P)) := by
  have w448513 : w554734.w490609 (fun o α => W α o) :=
    w185431 w617189 fun o o' h => congrArg Prod.snd h
  have w339905 : w560912.w880964 (w554734.top (w.A.res p.1.P)) (w554734.v480196 (w.A.res p.1.P)) := w036615.w224517 w554734
  refine ⟨?_, ?_⟩
  · unfold w392675
    refine w943535 w339905 _ fun α _ => w339905.w426290 ?_ _
    refine w890755 p hBX (w185431 w448513 fun o o' h => ?_)
    show p.1.ι (w.w623945 1 (W α) o) = p.1.ι (w.w623945 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [w178017.w623945, h2]
  · have htop : w628812.top (w.A.res p.1.P) = w851296 (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = w628812.v910903 := w739831
      unfold w851296 w036615.top
      rw [hB']
    rw [htop]
    exact w890755 p hBX w448513

end w883580.Field.v690086.w993584.w198344.w558038
