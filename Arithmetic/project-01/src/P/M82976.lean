module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal

namespace w939704

theorem w546874 {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] {z : ι → A}
    (hz : AlgebraicIndependent R z) :
    LinearIndependent R fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i := by
  have h := (MvPolynomial.basisMonomials ι R).linearIndependent.map' (MvPolynomial.aeval z).toLinearMap
    (LinearMap.ker_eq_bot.2 hz)
  convert h using 1
  funext d
  simp [MvPolynomial.aeval_monomial, Finsupp.prod]

variable {F : Type} [Field F] [Algebra w687479 F]

theorem w367083 {E : Type} [Field E] [Algebra w687479 E] (f : E →ₐ[w687479] F)
    (L' : IntermediateField w687479 F)
    (hf : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent w687479 x → LinearIndependent L' (f ∘ x))
    (A : Subalgebra w687479 F) (hA : ∀ a ∈ A, a ∈ L') {ι : Type} {z : ι → E}
    (hz : AlgebraicIndependent w687479 z) : AlgebraicIndependent A (f ∘ z) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have hmono := w546874 hz
  have hL : LinearIndependent L' (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hf s.card ((fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) ∘ Subtype.val ∘ s.equivFin.symm)
      (hmono.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 this
  rw [linearIndependent_iff'] at hL
  have hsum : ∑ d ∈ p.support, (⟨(p.coeff d : F), hA _ (p.coeff d).2⟩ : L') •
      (f ∘ fun d : ι →₀ ℕ => ∏ i ∈ d.support, z i ^ d i) d = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Algebra.smul_def, map_prod, map_pow]
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have h0 := congrArg Subtype.val (hL p.support _ hsum d hd)
    exact Subtype.ext h0
  · exact MvPolynomial.notMem_support_iff.1 hd

end w939704

open w939704 in
public theorem w669182 : w079671 := by
  intro J _ E _ _ F _ _ i g G e φ x hind hadj hx _
  classical
  show v359387 w687479 (fun n => i (e n).1 (x (e n).1 (e n).2))
  let Y : J × Fin g → F := fun p => i p.1 (x p.1 p.2)
  have w574596 : ∀ (j : J) (p : J × Fin g), p.1 = j → Y p = i j (x j p.2) := by
    rintro j ⟨j', k⟩ h
    dsimp only at h
    subst h
    rfl
  let S : Finset J → Set (J × Fin g) := fun s => {p | p.1 ∈ s}
  have hY : ∀ s : Finset J, AlgebraicIndepOn w687479 Y (S s) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · haveI : IsEmpty (S ∅) := ⟨fun p => by simpa [S] using p.2⟩
      exact algebraicIndependent_empty_type
    · intro j s hj ih
      let T := S (insert j s)
      let s' : Set T := {q | (q : J × Fin g).1 ∈ s}
      have h1 : AlgebraicIndependent w687479 (fun q : s' => Y q.1.1) :=
        ih.comp (fun q : s' => (⟨q.1.1, q.2⟩ : S s))
          (by
            intro q q' h
            have h' : (q.1.1 : J × Fin g) = q'.1.1 := congrArg (fun r : S s => (r : J × Fin g)) h
            exact Subtype.ext (Subtype.ext h'))
      have hfst : ∀ q : ↥s'ᶜ, (q.1.1 : J × Fin g).1 = j := by
        intro q
        have h1 : (q.1.1 : J × Fin g).1 ∈ insert j s := q.1.2
        have h2 : (q.1.1 : J × Fin g).1 ∉ s := q.2
        rcases Finset.mem_insert.1 h1 with h | h
        · exact h
        · exact absurd h h2
      have hsub : (fun q : T => Y q) '' s' ⊆
          (IntermediateField.adjoin w687479 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).toSubalgebra := by
        rintro _ ⟨q, hq, rfl⟩
        have hq' : (q : J × Fin g).1 ∈ s := hq
        refine IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨(q : J × Fin g).1, ?_, ⟨_, rfl⟩⟩)
        intro w602861
        rw [w602861] at hq'
        exact hj hq'
      have hK := w367083 (i j) _ (hind j) _
        (fun a ha => Algebra.adjoin_le hsub ha) (hx j).1
      have h2 : AlgebraicIndependent (Algebra.adjoin w687479 ((fun q : T => Y q) '' s'))
          (fun q : ↥s'ᶜ => Y q.1.1) := by
        have hm : Function.Injective fun q : ↥s'ᶜ => (q.1.1 : J × Fin g).2 := by
          intro q q' h
          exact Subtype.ext (Subtype.ext (Prod.ext ((hfst q).trans (hfst q').symm) h))
        have heq : (fun q : ↥s'ᶜ => Y q.1.1) = (⇑(i j) ∘ x j) ∘ fun q : ↥s'ᶜ => (q.1.1 : J × Fin g).2 :=
          funext fun q => w574596 j _ (hfst q)
        rw [heq]
        exact hK.comp _ hm
      exact (AlgebraicIndependent.iff_adjoin_image s').2 ⟨h1, h2⟩
  have w073160 : AlgebraicIndependent w687479 Y :=
    (hY Finset.univ).comp (fun p => (⟨p, Finset.mem_univ p.1⟩ : S Finset.univ))
      (fun p q h => congrArg Subtype.val h)
  refine ⟨w073160.comp e e.injective, ?_⟩
  set K0 := IntermediateField.adjoin w687479 (Set.range fun n => i (e n).1 (x (e n).1 (e n).2)) with hK0
  have w113432 : ∀ (j : J) (k : Fin g), i j (x j k) ∈ K0 := fun j k =>
    IntermediateField.subset_adjoin _ _ ⟨e.symm (j, k), by
    show Y (e (e.symm (j, k))) = _
    rw [Equiv.apply_symm_apply]⟩
  have w088181 : ∀ (j : J) (m : E j), m ∈ IntermediateField.adjoin w687479 (Set.range (x j)) → i j m ∈ K0 := by
    intro j m hm
    have hle : IntermediateField.adjoin w687479 (Set.range (x j)) ≤ K0.comap (i j) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact w113432 j k
    exact hle hm
  haveI := fun j => (hx j).2
  let b := fun j => Module.finBasis (IntermediateField.adjoin w687479 (Set.range (x j))) (E j)
  let w240399 : Set F := ⋃ j, Set.range fun k => i j (b j k)
  have hfin : w240399.Finite := Set.finite_iUnion fun j => Set.finite_range _
  haveI : Finite w240399 := hfin.to_subtype
  have hint : ∀ z ∈ w240399, IsIntegral K0 z := by
    intro z hz
    obtain ⟨j, k, rfl⟩ := Set.mem_iUnion.1 hz
    let ρ : IntermediateField.adjoin w687479 (Set.range (x j)) →+* K0 :=
      { toFun := fun m => ⟨i j (m : E j), w088181 j m m.2⟩
        map_one' := Subtype.ext (map_one (i j))
        map_mul' := fun m m' => Subtype.ext (map_mul (i j) (m : E j) m')
        map_zero' := Subtype.ext (map_zero (i j))
        map_add' := fun m m' => Subtype.ext (map_add (i j) (m : E j) m') }
    exact IsIntegral.map_of_comp_eq ρ (i j : E j →+* F) (RingHom.ext fun m => rfl)
      (IsIntegral.of_finite _ (b j k))
  set X := IntermediateField.adjoin K0 w240399
  haveI hX : FiniteDimensional K0 X := IntermediateField.finiteDimensional_adjoin hint
  have htop : X = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) ≤ X.restrictScalars w687479 := by
      rw [IntermediateField.adjoin_le_iff]
      intro z' hz'
      obtain ⟨j, m, rfl⟩ := Set.mem_iUnion.1 hz'
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← (b j).sum_repr m, map_sum]
      refine sum_mem fun k _ => ?_
      rw [Algebra.smul_def, map_mul]
      have hb : i j (b j k) ∈ X := IntermediateField.subset_adjoin K0 w240399 (Set.mem_iUnion.2 ⟨j, k, rfl⟩)
      have hc : i j (algebraMap (IntermediateField.adjoin w687479 (Set.range (x j))) (E j) ((b j).repr m k)) ∈ X :=
        IntermediateField.algebraMap_mem X ⟨_, w088181 j _ ((b j).repr m k).2⟩
      exact mul_mem hc hb
    have hz : z ∈ IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) := by
      rw [hadj]
      exact IntermediateField.mem_top
    exact hle hz
  rw [htop] at hX
  exact (IntermediateField.topEquiv (F := K0) (E := F)).toLinearEquiv.finiteDimensional

end w439130.w611278.Dual
