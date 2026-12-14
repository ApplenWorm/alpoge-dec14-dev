module
public import P.M54019
public import P.M88223
public import P.M43021
public import P.M89760

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial

namespace w178686

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w956208 (ω : w473788 ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.v080867 a o z D := by
  simp only [w473788.v080867, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem w118507 (ω : w473788 ρ) {C L : Type} [Field C] [Field L] [Algebra k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.v080867 a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.v080867 a o y D') := by
  simp only [w473788.v080867, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end w178686

theorem w250290 : w178686 := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam w605702
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := w178686.w995284 ω hω hξ hK hC lam w605702
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := w178686.w869573 hK q y t fun D i => by
    rw [w178686.w956208 ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.w402805 o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', w580876, hs, hy, w107972⟩ := w178686.w686094 (C := C) hρ G hx
  refine ⟨s.card, o', w580876, hs, hy, fun D D' w704827 i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨w063846, w378312⟩ := w671996.w924966 (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.v080867 a o' w580876 D') =
      ∑ a, lam i a • ω.v080867 a o' (fun l => algebraMap C (AlgebraicClosure C) (w580876 l)) w063846 := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      w178686.w118507 ω _ o' w580876 D' w063846 w378312]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.v080867 a o (fun l => σ (x l)) w063846 =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * w063846 (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← w178686.w956208 (C := C) ω lam o (fun l => σ (x l)) w063846 i, ← hxD (AlgebraicClosure C) σ w063846 i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.v080867 a o' w580876 D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have w573381 := fun a => w107972 (w063846.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at w573381
    simp only [w573381, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, w378312]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, w704827]

end w387988.w430892
