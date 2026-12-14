module
public import P.M28601
public import P.M50107
public import P.M89556
public import P.M38929

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open Polynomial w439130.V w439130.V.w618655 w439130.v262029.w988133.v645707.w764083

namespace w963612

theorem w812813 {γ ι S : Type} [CommRing S] {s : ℕ} (c : γ → S) (u : ι → S) (t : Fin s → S) (θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 (Sum.elim c u) t θ (W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom) =
      w930919 c t θ W := by
  unfold w930919
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [w021680]) (fun i => ?_)
  cases i <;> simp [w021680]

theorem w879679 {τ : Type} {b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (h : w596923 b F) :
    v686540 b b F := h

end w963612

open w963612 in
theorem w297534 : w312484 := by
  intro _ γ ι s b W D P hW w703229 w826361 hPb
  classical
  set W' : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
    W.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom with w793955
  have hW' : W'.Monic := hW.map _
  have w795580 : W'.natDegree = W.natDegree := hW.natDegree_map _
  set F := (D * P) ^ W'.natDegree %ₘ W' with hF
  have w340175 : v686540 b b W' := by
    refine ⟨natDegree_map_le.trans w703229.1, fun k => ?_⟩
    rw [coeff_map]
    have hinj : Function.Injective (Sum.map (Sum.inl : γ → γ ⊕ ι) (id : Fin s → Fin s)) :=
      Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩
    exact w439130.w642147.w451509.v861911.w756325.w903527 hinj (w703229.2 k)
  have hsF : v686540 b ((b + 2) ^ 4) F := by
    have h1 := w779533 (w879679 w826361) (w879679 hPb)
    have h2 := w108425 h1 W'.natDegree
    have hd : W'.natDegree ≤ b := w795580 ▸ w703229.1
    have h3 := w405528 hW' w340175 h2
    refine w587752 h3 le_rfl ?_
    have e1 : W'.natDegree * (b + b) ≤ b * (2 * b) := by nlinarith
    have e2 : W'.natDegree * (b + b + (b + 1) + (W'.natDegree + 1) * (b + b + 1)) ≤
        b * (3 * b + 1 + (b + 1) * (2 * b + 1)) := by
      apply Nat.mul_le_mul hd
      have : (W'.natDegree + 1) * (b + b + 1) ≤ (b + 1) * (2 * b + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have w694113 : (b + 1) * (W'.natDegree * (b + b)) ≤ (b + 1) * (b * (2 * b)) := Nat.mul_le_mul_left _ e1
    calc _ ≤ b * (3 * b + 1 + (b + 1) * (2 * b + 1)) + (b + 1) * (b * (2 * b)) + (b * (2 * b) + 2) := by
          linarith
      _ ≤ (b + 2) ^ 4 := by
          ring_nf
          nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4), Nat.zero_le (b ^ 2)]
  obtain ⟨κ, _, E, hE, hiff⟩ := w161533.w777818 F _ hsF.2
  refine ⟨κ, inferInstance, E, hE, fun S _ c u => ?_⟩
  rw [← hiff S (Sum.elim c u), hF, ← v570094.w138384 (Sum.elim c u) hW']
  refine forall_congr' fun S' => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun t =>
    forall_congr' fun θ => ?_
  have hcomp : algebraMap S S' ∘ Sum.elim c u = Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u) := by
    funext x; cases x <;> rfl
  rw [hcomp, w812813]
  have hmul : w930919 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ (D * P) =
      w930919 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D *
        w930919 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ P := by
    simp [w930919, eval₂_mul]
  rw [hmul]
  constructor
  · intro h w547309
    by_cases hD : w930919 (Sum.elim (algebraMap S S' ∘ c) (algebraMap S S' ∘ u)) t θ D = 0
    · rw [hD, zero_mul]
    · rw [h w547309 hD, mul_zero]
  · intro h w547309 hD
    exact (mul_eq_zero.mp (h w547309)).resolve_left hD

end w439130.v262029.w988133.v645707.w049159
