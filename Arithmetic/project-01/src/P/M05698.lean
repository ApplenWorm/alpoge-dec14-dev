module
public import P.M49725

@[expose] public section

namespace w439130.V.v817492
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.w966260.w738162
open Fintype (card)

theorem w757544 : w649252 := by
  intro hU w895881 w713276 w307406 w694793 hch w725415 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (w915254 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold w915254
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, w237852, w889951⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (w915254 e ρ) hf
  obtain ⟨q, w190203, hc, ht, hw, w765200, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 w725415 η w237852 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (w125640 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨w124366 p K e (2 ^ l) (l + 10 * g + 10) q, w713276 p K _ _ e _ _ q ht' w190203,
    w895881 p K _ _ e _ _ q hc ht', w307406 p K σ ν ρ l y _ _ e η w889951 q ht' hw hk, ?_⟩
  exact w694793 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw w765200

end w439130.V.v817492
