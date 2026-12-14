module

public import P.M88671

@[expose] public section

namespace w387988.w623502

open Module Polynomial IntermediateField
open w387988.w897473 w387988.w295499

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w899811 (𝓑 : v354052 k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.v185394 + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma w660523 (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem w440008 : w660241 := by
  classical
  intro hsmooth w694793 hdisc w061005 k K _ _ _ _ t A hK ht hA w092302
  obtain ⟨𝓑, rfl, w667559⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, w795580, hc⟩ := hdisc k K 𝓑
  have w675291 := (w694793 k K 𝓑).2.2.2.1 w667559
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have w432456 : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, w722735⟩ := w092302 c hc'
    refine w061005 k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy w722735
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (w660523 _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (w432456 c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := w899811 𝓑
  omega

end w387988.w623502
