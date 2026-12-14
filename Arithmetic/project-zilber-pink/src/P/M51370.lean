import Mathlib
import P.M33870
import P.M96595
import P.M28464
import P.M73119

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace

open scoped ComplexOrder

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem w214701 {α : Type} [DecidableEq α] (g : α → α) (f : α → ℂ)
    (hg : ∀ a, g (g a) = a) (hfix : ∀ a, g a ≠ a) (hf : ∀ a, f (g a) = star (f a))
    (w713276 : ∀ a, f a ≠ 0) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ a ∈ s, g a ∈ s) → 0 < ∏ a ∈ s, f a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs w005232
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hga : g a ∈ s.erase a := Finset.mem_erase.2 ⟨hfix a, w005232 a ha⟩
  have hc1 := Finset.card_erase_of_mem ha
  have w009678 := Finset.card_erase_of_mem hga
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  have htcl : ∀ b ∈ (s.erase a).erase (g a), g b ∈ (s.erase a).erase (g a) := by
    intro b hb
    simp only [Finset.mem_erase] at hb ⊢
    obtain ⟨hb1, hb2, w924906⟩ := hb
    refine ⟨?_, ?_, w005232 b w924906⟩
    · intro h
      apply hb2
      have := congrArg g h
      rwa [hg, hg] at this
    · intro h
      apply hb1
      rw [← h, hg]
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase _ f hga, ← mul_assoc]
  apply mul_pos
  · rw [hf a, ← starRingEnd_apply, Complex.mul_conj]
    exact Complex.zero_lt_real.2 (Complex.normSq_pos.2 (w713276 a))
  · exact ih _ (by omega) _ rfl htcl

theorem w796036 (x : M) (hx : x ≠ 0) (v : {v : InfinitePlace K // v.IsReal})
    (w573381 : v ∈ w685162 K M) : 0 < embedding_of_isReal v.2 (Algebra.norm K x) := by
  classical
  obtain ⟨φ, τ, hφ, hτ⟩ := v648205.w636409.w471841 (L := M) v
  have hτ1 : τ ≠ 1 := (v648205.w507089.v900284.w440977 v φ τ hφ hτ).1 w573381
  have hinv : ∀ σ : Gal(M/K), τ * (τ * σ) = σ := by
    intro σ
    ext y
    apply φ.injective
    simp only [AlgEquiv.mul_apply, hτ.eq, star_star]
  have hfix : ∀ σ : Gal(M/K), τ * σ ≠ σ := fun σ h => hτ1 (mul_eq_right.1 h)
  have hf : ∀ σ : Gal(M/K), φ ((τ * σ) x) = star (φ (σ x)) := fun σ => by
    rw [AlgEquiv.mul_apply, hτ.eq]
  have w713276 : ∀ σ : Gal(M/K), φ (σ x) ≠ 0 := fun σ =>
    (map_ne_zero φ).2 ((map_ne_zero σ).2 hx)
  have hP := w214701 (fun σ : Gal(M/K) => τ * σ) (fun σ => φ (σ x)) hinv hfix hf
    w713276 _ Finset.univ rfl (fun a _ => Finset.mem_univ _)
  have heq : ((embedding_of_isReal v.2 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : Gal(M/K), φ (σ x) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply, Algebra.norm_eq_prod_automorphisms,
      map_prod]
  rw [← heq] at hP
  exact Complex.zero_lt_real.1 hP

end v502187

end w836705

end w507089

end v648205
