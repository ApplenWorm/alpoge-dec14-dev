import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w575437

theorem w214285 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w553964 a = w553964 b) (h2 : w875373 a = w875373 b) :
    a = b := by
  simp only [w553964, w875373, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem w191113 {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w877134 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  exact w191113 σ (fun i => w (u i))

theorem w627610 (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, w877134]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact w191113 _ _

theorem w499819 {D : Derivation K F F} {u : Fin 4 → F} (h : w439130.w559789.w897359 D u)
    (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, hij⟩ := h.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem w280035 [CharZero K] {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have w713276 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.w579066 2 := by
    refine w214285 ((Valuation.ne_zero_iff _).2 w713276) ((Valuation.ne_zero_iff _).2 w713276)
      (S.size d 2) ?_
    rw [hc, S.w342915]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end w575437

theorem w575437 : w518447 := by
  intro w607907 w070485 w106401 hO w322731 K F _ _ _ _ _ D u w050337 S q0 q hb w029106 hf
  have h0 : S.w579066 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases w800715 : w135607 D S.w579066 S.δ0 q0 u
  · by_cases hz : w381277 D S.w579066 u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have w511109 := (w607907 K F D u w050337 S.w579066 S.δ0 q0 h0 S.w121116 w029106).2.1
      have w417855 := w575437.w499819 w050337 σ
      have w130709 : w135607 D S.w579066 S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [w511109 σ]
        exact w800715 (σ * τ) E hE
      have hnn : o153732 D S.w579066 (u ∘ σ) < f670928 D S.w579066 (u ∘ σ) := by
        rw [w575437.w627610]
        exact hi
      obtain ⟨f, hf1, hf2, w698407⟩ := (w322731 K F D (u ∘ σ) w417855 S q0 q hb w029106 hf w130709 hnn).1
      refine ⟨f, hf1, fun d => ?_, w698407⟩
      have e := (w607907 K F D u w050337 (S.w d) (S.δ d) (q d) (w575437.w280035 S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold v739766 at h ⊢
      rwa [e] at h
    · by_cases ho : w831674 S.w579066 u
      · exact (hO K F D u w050337 S q0 q hb w029106 hf w800715 hz ho).1
      · exact (w106401 K F D u w050337 S q0 q hb w029106 hf w800715 hz ho).1
  · exact w070485 K F D u w050337 S q0 q hb w029106 hf w800715

end w439130.w559789
