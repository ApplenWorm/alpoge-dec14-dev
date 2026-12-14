module
public import P.M57073

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w932462

private theorem w756674 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w385771 {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (w : σ → A)
    (q : MvPolynomial σ ℤ) : aeval (fun l => g (w l)) q = g (aeval w q) :=
  w756674 g.toIntAlgHom w q

theorem w714444 (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) (ξ : Fin (S.r + 1) → Ω) (hP : P.v753664 ξ)
    (O : ValuationSubring Ω) (hE : ∀ c, algebraMap S.E Ω c ∈ O) (hξ : w737083 S.ω.Λ O ξ) {N : ℕ}
    (s : Fin N → S.G.v294081 S.E) (w737203 : Fin (S.r + 1)) (q : MvPolynomial (Fin (S.r + 1)) ℤ)
    (hcov : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.v294081 M),
      ∃ j, ∀ τ, ∃ x, (X - S.const M (S.v089970 τ (s j))).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0) :
    ∃ j, ∀ τ, ∃ x, (P - S.const Ω (S.v089970 τ (s j))).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
      (aeval x q)⁻¹ ∈ O := by
  classical
  let f : S.E →+* O := (algebraMap S.E Ω).codRestrict O hE
  let π : O →+* IsLocalRing.ResidueField O := IsLocalRing.residue O
  letI : Algebra S.k O := (f.comp (algebraMap S.k S.E)).toAlgebra
  letI : Algebra S.E (IsLocalRing.ResidueField O) := (π.comp f).toAlgebra
  letI : Algebra S.k (IsLocalRing.ResidueField O) := ((π.comp f).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E (IsLocalRing.ResidueField O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : O →ₐ[S.k] Ω :=
    { O.subtype with commutes' := fun c => (IsScalarTower.algebraMap_apply S.k S.E Ω c).symm }
  let φ : O →ₐ[S.k] IsLocalRing.ResidueField O := { π with commutes' := fun _ => rfl }
  obtain ⟨o, w122053, w938824, w509855⟩ := hξ
  let a : Fin (S.r + 1) → O := fun l => ⟨ξ l / ξ o, w509855 l⟩
  have hPa : P.v753664 fun l => i (a l) := by
    have h := hP.smul (inv_ne_zero w938824)
    have he : (fun l => i (a l)) = (ξ o)⁻¹ • ξ := funext fun l => by
      show ξ l / ξ o = (ξ o)⁻¹ * ξ l
      rw [div_eq_inv_mul]
    rw [he]
    exact h
  have hao : a o = 1 := Subtype.ext (div_self w938824)
  obtain ⟨X, hX⟩ : ∃ X : S.G.v294081 (IsLocalRing.ResidueField O), X.v753664 fun l => φ (a l) := by
    refine w473788.v294081.w345183 S.homogeneous (fun t => ?_) ⟨o, w122053, by show φ (a o) ≠ 0; rw [hao, map_one]; exact one_ne_zero⟩
    have h0 := hPa.v754373 S.homogeneous t
    rw [w756674 i a] at h0
    rw [w756674 φ a, (map_eq_zero_iff i Subtype.val_injective).1 h0, map_zero]
  obtain ⟨j, hj⟩ := hcov (IsLocalRing.ResidueField O) X
  refine ⟨j, fun τ => ?_⟩
  obtain ⟨x', hx', w783160, w845003⟩ := hj τ
  obtain ⟨o', y, -, hy⟩ := w473788.v294081.w940428 S.homogeneous (S.v089970 τ (s j))
  have w635256 : (S.const Ω (S.v089970 τ (s j))).v753664 fun l => i (f (y l)) :=
    S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hy
  have w167360 : (S.const (IsLocalRing.ResidueField O) (S.v089970 τ (s j))).v753664 fun l => φ (f (y l)) :=
    S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E (IsLocalRing.ResidueField O)) hy
  obtain ⟨z, w646642, w926280⟩ := S.G.w518514 i Subtype.val_injective φ a (fun l => f (y l)) hPa w635256 hX w167360
  obtain ⟨u, hu, hzu⟩ := hx'.w317189 w926280
  have w147078 : ∀ l, π (z l) = u * x' l := fun l => congrFun hzu l
  have w884877 : π (z w737203) = u := by rw [w147078, w783160, mul_one]
  obtain ⟨b, hb⟩ : ∃ b : O, z w737203 * b = 1 :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [w884877]; exact hu)).exists_right_inv
  have w098653 : (b : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one (congrArg Subtype.val hb)
  have hπ : ∀ l, π (z l * b) = x' l := fun l => by
    have h1 : u * π b = 1 := by rw [← w884877, ← map_mul, hb, map_one]
    rw [map_mul, w147078]
    linear_combination x' l * h1
  obtain ⟨c, hc⟩ : ∃ c : O, aeval (fun l => z l * b) q * c = 1 := by
    refine ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_).exists_right_inv
    rw [← w385771 π]
    simp only [hπ]
    exact w845003
  have w515693 : ((aeval (fun l => z l * b) q : O) : Ω) * (c : Ω) = 1 := congrArg Subtype.val hc
  have hx : aeval (fun l => i (z l * b)) q = ((aeval (fun l => z l * b) q : O) : Ω) :=
    w385771 (algebraMap O Ω) _ q
  refine ⟨fun l => i (z l * b), ?_, ?_, ?_, fun l => (z l * b).2, ?_⟩
  · have h := w646642.smul w098653
    have he : (fun l => i (z l * b)) = (b : Ω) • fun l => i (z l) := funext fun l => by
      show (z l : Ω) * b = (b : Ω) * z l
      ring
    rw [he]
    exact h
  · show ((z w737203 * b : O) : Ω) = 1
    rw [hb]
    rfl
  · rw [hx]
    exact left_ne_zero_of_mul_eq_one w515693
  · rw [hx, inv_eq_of_mul_eq_one_right w515693]
    exact c.2

end w932462

end w387988.w430892
