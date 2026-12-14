module
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Cotangent

@[expose] public section

namespace w729997

variable (P : Type*) {S : Type*} [CommRing P] [CommRing S] [Algebra P S]

def w721116 (I : Ideal S) : Ideal S where
  carrier := {c | ∃ δ : Derivation P S I.Cotangent, ∀ f : I, δ f = c • I.toCotangent f}
  add_mem' := by
    rintro a b ⟨δ, hδ⟩ ⟨ε, hε⟩
    exact ⟨δ + ε, fun f ↦ by simp [hδ, hε, add_smul]⟩
  zero_mem' := ⟨0, fun f ↦ by simp⟩
  smul_mem' := by
    rintro a b ⟨δ, hδ⟩
    exact ⟨a • δ, fun f ↦ by simp [hδ, mul_smul]⟩

variable {P}

theorem w986587 {I : Ideal S} {c : S} :
    c ∈ w721116 P I ↔
      ∃ δ : Derivation P S I.Cotangent, ∀ f : I, δ f = c • I.toCotangent f := Iff.rfl

theorem w767864 (I : Ideal S) : I ≤ w721116 P I :=
  fun c hc ↦ ⟨0, fun f ↦ by rw [Derivation.zero_apply, Ideal.Cotangent.smul_eq_zero_of_mem hc]⟩

private theorem w980632 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) {x : S} (hx : x ∈ I ^ 2) : E x ∈ I ^ 2 := by
  rw [sq] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hI b hb)) (Ideal.mul_mem_mul hb (hI a ha))
  · rw [map_add]
    exact add_mem hx hy

private def w526739 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) : I.Cotangent →+ I.Cotangent :=
  QuotientAddGroup.lift (I • ⊤ : Submodule S I).toAddSubgroup
    { toFun := fun f ↦ I.toCotangent ⟨E f, hI f f.2⟩
      map_zero' := by
        rw [← map_zero I.toCotangent]
        exact congrArg _ (Subtype.ext (by simp))
      map_add' := fun f g ↦ by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (by simp)) }
    (fun x hx ↦ by
      rw [AddMonoidHom.mem_ker]
      change I.toCotangent _ = 0
      rw [Ideal.toCotangent_eq_zero]
      refine w980632 E hI ?_
      rw [← Ideal.toCotangent_eq_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx)

private theorem w708631 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) (f : I) :
    w526739 E hI (I.toCotangent f) = I.toCotangent ⟨E f, hI f f.2⟩ :=
  rfl

private theorem w219467 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) (s : S) (n : I.Cotangent) :
    w526739 E hI (s • n) = E s • n + s • w526739 E hI n := by
  obtain ⟨f, rfl⟩ := I.toCotangent_surjective n
  rw [← map_smul, w708631, w708631, ← map_smul, ← map_smul,
    ← map_add]
  refine congrArg _ (Subtype.ext ?_)
  simp only [Submodule.coe_smul, Submodule.coe_add, smul_eq_mul, Derivation.leibniz]
  ring

theorem w349177 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hP : ∀ p : P, E (algebraMap P S p) ∈ (algebraMap P S).range)
    (hI : ∀ f ∈ I, E f ∈ I) {c : S} (hc : c ∈ w721116 P I) :
    E c ∈ w721116 P I := by
  obtain ⟨δ, hδ⟩ := hc
  set L := w526739 E hI
  have hD : ∀ a b : S, L (δ (a * b)) - δ (E (a * b)) =
      a • (L (δ b) - δ (E b)) + b • (L (δ a) - δ (E a)) := by
    intro a b
    rw [δ.leibniz, map_add, w219467, w219467, E.leibniz, smul_eq_mul,
      smul_eq_mul, map_add, δ.leibniz, δ.leibniz]
    simp only [smul_sub]
    abel
  have hA : ∀ p : P, L (δ (algebraMap P S p)) - δ (E (algebraMap P S p)) = 0 := by
    intro p
    obtain ⟨q, hq⟩ := hP p
    rw [← hq]
    simp [Derivation.map_algebraMap]
  refine ⟨Derivation.mk' { toFun := fun s ↦ L (δ s) - δ (E s), map_add' := ?_, map_smul' := ?_ } hD,
    fun f ↦ ?_⟩
  · intro a b
    simp only [map_add]
    abel
  · intro p s
    rw [RingHom.id_apply, Algebra.smul_def, hD, hA, smul_zero, add_zero, algebraMap_smul]
  · have h2 : δ (E f) = c • I.toCotangent ⟨E f, hI f f.2⟩ := hδ ⟨E f, hI f f.2⟩
    change L (δ f) - δ (E f) = E c • I.toCotangent f
    rw [hδ f, w219467, w708631, h2, add_sub_cancel_right]

end w729997
