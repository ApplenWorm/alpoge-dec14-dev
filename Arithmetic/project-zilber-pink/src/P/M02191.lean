module
public import P.M87540
public import P.M28274
public import P.M30734

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w150658
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w505148 (w : w178017 L) (B : w036615) : w560912.w746031 (B.top w.W) (B.v480196 w.W) 0 := by
  rw [(w979953 w.tov166225 B).w584887]; simp

theorem w283195 (w : w178017 L) (B : w036615) (l : List w.W.M.F)
    (h : ∀ x ∈ l, w560912.w746031 (B.top w.W) (B.v480196 w.W) x) :
    w560912.w746031 (B.top w.W) (B.v480196 w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using w505148 w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact w342815 w.tov166225 B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem w041151 (w : w178017 L) (B : w036615) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, w560912.w746031 (B.top w.W) (B.v480196 w.W) (u i)) : w560912.w746031 (B.top w.W) (B.v480196 w.W) (w381257 s u) := by
  unfold w381257
  exact w283195 w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem w372368 (w : w178017 L) (B : w036615) (l : List w.W.M.F)
    (h : ∀ x ∈ l, w560912.w746031 (B.top w.W) (B.v480196 w.W) x) (h0 : ∀ x ∈ l, w530770 (B.v480196 w.W) x = 0) :
    w530770 (B.v480196 w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have w339905 := (w979953 w.tov166225 B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := w283195 w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [w339905.w772878 (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem w629149 (w : w178017 L) (B : w036615) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, w560912.w746031 (B.top w.W) (B.v480196 w.W) (u i)) (h0 : ∀ i, w530770 (B.v480196 w.W) (u i) = 0) :
    w530770 (B.v480196 w.W) (w381257 s u) = 0 := by
  unfold w381257
  refine w372368 w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem w587666 {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc g w465045 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.w668408 N) (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (hL : w369767 (fun o α => w046264 α o)) (α : κ) (B : w036615)
    (hB : B.Is (w046264 α)) (hoff : B.w490609 (fun o (β : {β // β ≠ α}) => w046264 β o)) :
    w560912.w746031 (B.top w.W) (B.v480196 w.W) (K.U.w978769 N hN w046264) := by
  haveI := w.tov166225.toExt.w175832
  obtain ⟨hu, -⟩ := w834876.1 hL
  obtain ⟨Λ, w167635, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.w978769 N hN w046264 = w381257 Finset.univ fun γ => Λ.part γ (w046264 γ) := (w167635 w046264 hL).symm
  rw [e]
  refine w041151 w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact w392941 w.tov166225 B (w352282.w576648 hB (Λ.fix γ _ (hu γ)))
  · have w573381 : B.w490609 (w046264 γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (w708877 w.tov166225 B (Λ.w252960 γ _ (hu γ)) (v050344.v187697 (Λ.fix γ _ (hu γ)) w573381)).1

theorem w766885 {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc g w465045 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.w668408 N) (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (hL : w369767 (fun o α => w046264 α o)) (B : w036615)
    (hoff : B.w490609 (fun o α => w046264 α o)) :
    w560912.w746031 (B.top w.W) (B.v480196 w.W) (K.U.w978769 N hN w046264) ∧ w530770 (B.v480196 w.W) (K.U.w978769 N hN w046264) = 0 := by
  haveI := w.tov166225.toExt.w175832
  obtain ⟨hu, -⟩ := w834876.1 hL
  obtain ⟨Λ, w167635, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.w978769 N hN w046264 = w381257 Finset.univ fun γ => Λ.part γ (w046264 γ) := (w167635 w046264 hL).symm
  have hk : ∀ γ, w560912.w746031 (B.top w.W) (B.v480196 w.W) (Λ.part γ (w046264 γ)) ∧ w530770 (B.v480196 w.W) (Λ.part γ (w046264 γ)) = 0 := by
    intro γ
    have w573381 : B.w490609 (w046264 γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := w708877 w.tov166225 B (Λ.w252960 γ _ (hu γ)) (v050344.v187697 (Λ.fix γ _ (hu γ)) w573381)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨w041151 w B _ _ fun γ => (hk γ).1,
    w629149 w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end w883580.Field.v690086.w993584.w150658
