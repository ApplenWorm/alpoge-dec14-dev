module
public import P.M39842
public import P.M48751

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)
open w439130.w966260.w930355.w161731 (w423254 w748342 w856059 w289370)
open Fintype (card)

namespace w555364

def w516077 (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem w936665 {σ : Type} (i : σ) : w526300 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, w289370]
  rfl

theorem w165398 {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    v721114 N b (w516077 s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (w748342 _ _).trans ?_
    rw [w423254, w936665, mul_one]
    refine (w856059 _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, w526300 (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (w748342 _ _).trans (by rw [w936665, w936665])
      _ = s := by simp

theorem w300737 {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (w516077 s) =
      -(∑ i, x i * w i) * z := by
  simp [w516077, map_sum]

theorem w565552 (a L : ℕ) : L + 2 + w353121 a 1 + w353121 (a + 2) 1 ≤ L + w353121 a 2 := by
  simp only [w353121, pow_one]
  nlinarith

end w555364

open w555364 in
theorem w432617 : w555364 := by
  intro w546358 w505907 _ w133031 w497603 hInv w875132 w183807 F _ 𝒢 a X L f v hR hf w573381
  obtain ⟨hsa, w073567, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have w462571 : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, w308868, w307765, w659561⟩ := w875132 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have w979316 : ∀ o, 𝒢.w799124 X (L + 1) (y o) := by
    rintro (_ | i)
    · exact w546358 F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (w505907 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.w799124 X (L + 1 + w353121 a 1) (aeval y (pderiv o Q)) := fun o =>
    w133031 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard w979316 (w308868 o)
  have w262821 : 𝒢.w131981 a X (L + 1 + w353121 a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (w920146 hX1 le_rfl (w666759 ?_) hs)⟩
    have := w565552 a L
    rw [w231645]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    w497603 F 𝒢 a X (L + 1 + w353121 a 1) _ w262821 (hw none) w659561
  have hui : 𝒢.w799124 X (L + 1 + w353121 a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + w353121 a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← w183807 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v w307765, mul_assoc, mul_inv_cancel₀ w659561, mul_one]
  have w591344 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.w799124 X (L + 2 + w353121 a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact w546358 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact w546358 F 𝒢 X L X _ _ hX1 le_rfl (by omega) (w573381 i)
    · exact w546358 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have w439582 : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + w353121 a 1) :=
    (show 3 ≤ size 1 by decide).trans (w666759 (by omega))
  have w324854 : 𝒢.s ≤ X ^ size (L + 2 + w353121 a 1) :=
    ((v986156 _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := w133031 F 𝒢 (a + 2) X (L + 2 + w353121 a 1) _ _ (w516077 𝒢.s) (by omega)
    (by omega) hX w439582 w591344 (w165398 hsize w324854)
  rw [w300737, ← hvf] at key
  exact w546358 F 𝒢 X _ X _ _ hX1 le_rfl (w565552 a L) key

end w439130.V.w121505
