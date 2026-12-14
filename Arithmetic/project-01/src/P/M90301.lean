import P.M13966

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open w439130.One (lead)

namespace w751225
variable {F ι : Type} [Field F] {s : ℕ}

theorem w238415 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * w849024 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [w849024, Matrix.mul_apply]

theorem v230108 (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem w312212 [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have w713276 : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact w713276 (hV (funext fun i => (hι ⟨i⟩).elim))

theorem w470561 (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end w751225

open w751225 in
theorem w208643 : w751225 := by
  intro w807590 w247499 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨w960863, w728376, w240261⟩ := w807590 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := w312212 V hSt.1
  have key := w247499 F ι j (w849024 V C j) Φ S w960863 w728376 T o o' ?_ ?_
  · rw [← w470561 j (fun k => Real.log (w109674 V (fun i => C i k)))]
    simpa only [w240261] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := v230108 τ₀ j τ
    have h := ho w hw τ'
    rw [w238415, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := v230108 τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, w849024, Matrix.submatrix_submatrix] using h

end w439130.w078010
