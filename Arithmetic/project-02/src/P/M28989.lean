module
public import P.M48503
public import P.M94844

@[expose] public section

noncomputable section
namespace w387988.w430892.w444178
open MvPolynomial

namespace w839857
variable (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def v812463 (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem w121875 (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (v812463 S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem w382321 (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (v812463 S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem w343323 {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.w402805 o ξ) :
    S.ω.w402805 o (v812463 S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((w382321 S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def v243971 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem w567517 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (v243971 S D hD x : Ω) = D x := rfl

theorem w765397 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.v080867 a o (v812463 S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.v080867 a o ξ D := by
  simp only [w473788.v080867, IntermediateField.coe_sum, IntermediateField.coe_mul, w382321, hD]
  rfl

theorem w716056 {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.v753664 ξ)
    (ho : S.ω.w402805 o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.w911943 D P a = S.ω.v080867 a o ξ D := by
  rw [w192698.w911943, w473788.w606158.w326862 S.G S.homogeneous a _ hP ho]
  rfl

end w839857

open w839857 in
theorem w231252 (hCK : w626593) (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.w402805 o ξ) (hP : P.v753664 ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.w911943 D P = e s)
    (w477261 : ∀ D : Derivation S.E Ω Ω, S.w911943 D P = ∑ s, S.w911943 D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.w911943 D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.w911943 D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with w423438
  have w323261 := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (v812463 S ξ)
    (w343323 S ho) (w121875 S ξ)).1
  obtain ⟨m, f, hf⟩ := w323261
  refine ⟨m, f, fun j => ?_, fun D hD w225853 => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := w671996.w924966 (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [w716056 S hP ho, ← w765397 S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := v243971 S D hD
    choose w878712 hDs using he
    have hwe : ∀ s a, ((S.ω.v080867 a o (v812463 S ξ) (v243971 S (w878712 s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (w765397 S (w878712 s) _ (fun _ => rfl) a o).trans
        ((w716056 S hP ho (w878712 s) a).symm.trans (congrFun (hDs s).2 a))
    have w860526 : w243684 (fun (D : Derivation S.E K K) a => S.ω.v080867 a o (v812463 S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := w671996.w924966 (K := Ω) U
      have w641463 : ∀ b, ((D' (S.ω.v080867 b o (v812463 S ξ) U) : K) : Ω) = D (S.w911943 U' P b) := by
        intro b
        rw [w567517, w765397 S U' U (fun x => (hU' x).symm) b o, w716056 S hP ho]
      refine ⟨∑ s, D' (S.ω.v080867 (σ s) o (v812463 S ξ) U) • v243971 S (w878712 s) (hDs s).1, funext fun a => ?_⟩
      have w745081 := congrFun (map_sum (w196361.w594367 (E := S.E) S.ω o (v812463 S ξ))
        (fun s => D' (S.ω.v080867 (σ s) o (v812463 S ξ) U) • v243971 S (w878712 s) (hDs s).1) Finset.univ) a
      simp only [map_smul, w196361.w477108, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at w745081
      have w217862 := congrFun (w477261 U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at w217862
      apply Subtype.ext
      calc ((D' (S.ω.v080867 a o (v812463 S ξ) U) : K) : Ω) = D (S.w911943 U' P a) := w641463 a
        _ = D (∑ s, S.w911943 U' P (σ s) * e s a) := by rw [w217862]
        _ = ∑ s, D (S.w911943 U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, w225853, mul_comm]
        _ = _ := by
          beta_reduce
          rw [w745081, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, w641463, hwe]
    have hmem := (hf fun a => S.ω.v080867 a o (v812463 S ξ) D').1 ⟨D', w860526, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [w716056 S hP ho, ← w765397 S D D' (fun _ => rfl) a o, ← hca]
    rfl

end w387988.w430892.w444178
