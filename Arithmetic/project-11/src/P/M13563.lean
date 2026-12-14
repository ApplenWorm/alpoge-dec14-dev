import P.M25056

namespace w403962.w820376.v477383
open w820376.w552837
open Fintype (card)

namespace w103119

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def v249773 (κ : w289150 σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem w567890 : Function.Injective (v249773 : w289150 σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [v249773, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def w415649 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem w936243 {W : ℕ} {κ : w289150 σ s s' r} (h : κ.w225876 W) :
    v249773 κ ∈ w415649 σ s s' r W := by
  simp only [w415649, v249773, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
    Finset.mem_Icc, true_and, and_true]
  intro l
  have := h.1 l
  omega

theorem w120720 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem w518965 (W : ℕ) : (w415649 σ s s' r W).card ≤ w410924 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have w581741 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, w581741, Finset.prod_const, Finset.card_univ, hN]
  simp only [w415649, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := w120720 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold w410924
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end w103119

open w103119 in
theorem w071665 : w103119 := by
  intro σ _ _ s s' r W
  have hsub : v249773 '' {κ : w289150 σ s s' r | κ.w225876 W} ⊆ ↑(w415649 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact w936243 hκ
  have hinj : Set.InjOn v249773 {κ : w289150 σ s s' r | κ.w225876 W} := w567890.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (v249773 '' {κ : w289150 σ s s' r | κ.w225876 W}).ncard ≤
        (↑(w415649 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (w415649 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ w410924 (card σ + r) s' W := w518965 W

end w403962.w820376.v477383
