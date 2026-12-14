module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w178686
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w995284

def v248192 (ω : w473788 ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.v080867 a o ξ D
  map_add' D D' := by
    simp only [w473788.v080867, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [w473788.v080867, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem w852433 (ω : w473788 ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    v248192 ω o ξ lam D = ∑ a, lam a • ω.v080867 a o ξ D := rfl

end w995284

open w995284 in
theorem w995284 [CharZero k] (ω : w473788 ρ) (hω : ω.v556251)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.w402805 o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (w605702 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.v080867 a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.v080867 a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := w671996.w741882 (C := C) hK
  have w275887 : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose w665140 w319989 using fun j =>
    w671996.v682046 (C := K) (K := K) w275887 fun l => if l = j then (1 : K) else 0
  have w169380 : ∀ j l, w665140 j (algebraMap C K (y l)) = if l = j then 1 else 0 := w319989
  have w225853 : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, v248192 ω o ξ (lam i) d = 0 := by
    intro d hd i
    have w385885 : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      w671996.w715105 (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, w573381⟩ := w671996.w141057 d w385885
    have w990265 : (⇑v : K → K) = ⇑d := funext w573381
    have h := w605702 v i
    rw [w990265] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = v248192 ω o ξ (lam i) (w665140 j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (w665140 j).restrictScalars k
    have w005232 := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := w671996.w141057 (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(w665140 j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := w225853 w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [w169380, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have w427727 : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have w961853 := w605702 v i
    calc v (v248192 ω o ξ (lam i) (w665140 j)) = ∑ a, lam i a • v (ω.v080867 a o ξ (w665140 j)) := by
          rw [w852433, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (w665140 j (ω.v080867 a o ξ v) + ω.v080867 a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [w427727, ← w005232 a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = w665140 j (∑ a, lam i a • ω.v080867 a o ξ v) + v248192 ω o ξ (lam i) w := by
          rw [w852433, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (w665140 j).map_smul]
      _ = 0 := by rw [w961853, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • w665140 j) x = ∑ j, D (algebraMap C K (y j)) * w665140 j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • w665140 j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := w225853 (D - ∑ j, D (algebraMap C K (y j)) • w665140 j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [w169380, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← w852433, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end w387988.w430892.w178686
