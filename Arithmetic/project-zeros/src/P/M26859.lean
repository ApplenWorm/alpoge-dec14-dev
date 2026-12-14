module

public import P.M57794
public import P.M19127

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w855045

open w357961 w883580 w883580.Field w903466 w920300.v493898.w704916
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w903385 (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem w806957 {k b : ℕ} (v : Fin k) (i : Fin b) :
    w903385 k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [w903385]) (Fin.ext (by simp [w903385]))

theorem w258704 {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    w903385 k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [w903385]) (Fin.ext (by simp [w903385]))

theorem w109293 {k b : ℕ} (v : Fin k) (j : Fin b) :
    w903385 k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [w903385]) (Fin.ext (by simp [w903385]))

theorem w910227 {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, w904492.w327685 (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      v515891 h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).w530411 ((v515891 h u b).w530411 (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (w223589 L σ) := by
  refine ⟨w903385 k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [w522079.w067265]
  ext x
  rw [v747052.Sub.w708436]
  unfold v515891
  constructor
  · intro hx
    rw [w904492.w380618] at hx
    refine ⟨x ∘ w903385 k b, ?_, by ext p; simp⟩
    rw [v747052.Sub.w509559, v747052.Sub.w509559]
    refine ⟨?_, ?_, ?_⟩
    · rw [v747052.Sub.v254729, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (w903385 k b (Sum.inl (v, i)))
      rw [w806957] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        v747052.Sub.v254729, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [w904492.w380618]
      rintro ⟨v, j⟩
      have hxj := hx (w903385 k b (Sum.inr (Sum.inl (v, j))))
      rw [w258704] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [w258704] using hxj
    · rw [v747052.Sub.v909321]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [v747052.Sub.w509559, v747052.Sub.w509559, v747052.Sub.v254729, Submodule.mem_bot, w904492.w380618] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [w904492.w380618]
    intro p
    rcases hs : (w903385 k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = w903385 k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = w903385 k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, w258704]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = w903385 k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, w109293]
      simp only
      rw [htop v _ (by push_cast; linarith), v747052.Sub.v909321]
      exact Submodule.mem_top

end w920300.v493898.w704916.w855045
