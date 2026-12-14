module
public import P.M30483
public import P.M98193
public import P.M38826
public import P.M42752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w085601 (sc : w816080) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, w604244 sc.n (a (γ, τ'))

def w725294 (sc : w816080) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, w081091 sc.n (a (γ, τ')) (a (γ, τ'))

structure w889322 (sc : w816080) (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (w131897 → w778835 w.D (w340002 γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  w252960 : ∀ γ (X : w131897 → w778835 w.D (w340002 γ)), w369767 X → w521195 (part γ X)
  fix : ∀ γ (X : w131897 → w778835 w.D (w340002 γ)), w369767 X → w080701.v050344 X (part γ X)
  w973593 : ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), (∀ γ, w369767 (X γ)) →
    w.w937997 sc a (fun γ => w.w623945 1 (X γ)) (w381257 Finset.univ fun γ => part γ (X γ))
  w666091 : ∀ γ (X : w131897 → w778835 w.D (w340002 γ)), w369767 X → |w530770 (part γ X) (w851296 w.W X) - w085601 sc a γ| ≤ o
  neg_le : ∀ γ (X : w131897 → w778835 w.D (w340002 γ)), w369767 X → ∀ B : w036615, w225675 (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -w085601 sc a γ - o ≤ w530770 (part γ X) (B.v480196 w.W)
  gram : ∀ γ (X : w131897 → w778835 w.D (w340002 γ)), w369767 X → |w225675 (part γ X) ^ 2 - w725294 sc a γ| ≤ o
  w803044 : ∀ γ (X : w131897 → w778835 w.D (w340002 γ)), w369767 X →
    w225675 (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem w211805 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : w081091 n 0 b = 0 := by
  simp [w081091]

private theorem w549102 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : w081091 n b 0 = 0 := by
  simp [w081091]

private theorem w379703 (n : ℕ) : w604244 n 0 = 0 := by
  simp [w604244]

private theorem w964620 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    w081091 n b b = w604244 n b := by
  unfold w081091 w604244
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem w148277 (sc : w816080) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (w254759 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : w725294 sc a γ = w085601 sc a γ := by
  classical
  have hg : ∀ τ' τ'', w081091 sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then w604244 sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', w964620 _ _ (w254759 γ)]
    · rw [hβ γ τ' h', w211805]
    · rw [hβ γ τ'' h, w549102]
  unfold w725294 w085601
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, w379703])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : w816080} {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def w889322.v749107 (Λ : w.w889322 sc ν w340002 a o) (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) : w.W.M.F :=
  w381257 Finset.univ fun γ => Λ.part γ (X γ)

theorem w889322.w657814 (Λ : w.w889322 sc ν w340002 a o) {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hX : ∀ γ, w369767 (X γ)) :
    w.w937997 sc a (fun γ => w.w623945 1 (X γ)) (Λ.v749107 X) :=
  Λ.w973593 X hX

theorem w889322.w704492 (Λ : w.w889322 sc ν w340002 a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (w254759 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)}
    (hX : w369767 (fun t γ => X γ t)) :
    |w225675 (Λ.v749107 X) ^ 2 - ∑ γ, w085601 sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := w834876.mp hX
  have hx : ∀ γ, w521195 (Λ.part γ (X γ)) ∧ w080701.v050344 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.w252960 γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : w225675 (Λ.v749107 X) ^ 2 = ∑ γ, w225675 (Λ.part γ (X γ)) ^ 2 :=
    (w154686 (h := w.tov166225) hI hx hx).2.1
  have hg : ∀ γ, w725294 sc a γ = w085601 sc a γ := w148277 sc β hβ w254759
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (w225675 (Λ.part γ (X γ)) ^ 2 - w085601 sc a γ)|
      ≤ ∑ γ, |w225675 (Λ.part γ (X γ)) ^ 2 - w085601 sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w472892 : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure w613840 (w688360 : w816080) (σ : L ≃ₐ[ℚ] L) (κ : Type) (w032288 : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  w277285 : ∀ (α : κ) (N : ℕ) [NeZero N], w688360.Y ^ w688360.n * (β * w688360.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ w688360.T → w.w514595 w688360 σ N (w032288 α)

variable {w}

def w613840.w668408 {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.w613840 w688360 σ κ w032288 β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ w688360.Y ^ w688360.n * (β * w688360.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ w688360.T

def w613840.w978769 {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.w613840 w688360 σ κ w032288 β c) (N : κ → ℕ) (hN : U.w668408 N) (X : ∀ α, w131897 → w778835 w.D (N α)) : w.W.M.F :=
  w381257 Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.w277285 α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end w178017

end w883580.Field.v690086
