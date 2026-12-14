import Mathlib

namespace w947660
namespace w165449

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]

section Coord

variable [Algebra (MvPolynomial ι k) S]

noncomputable def v724479 (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

theorem w581783 (i : ι) :
    v724479 k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl

end Coord

section Main

variable [Algebra (MvPolynomial ι k) S] [Algebra k S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

include ι

private theorem w781055 :
    ∃ b : Module.Basis ι S (KaehlerDifferential k S),
      ∀ i : ι, b i = KaehlerDifferential.D k S (v724479 k ι S i) := by
  have h : IsBaseChange S (KaehlerDifferential.map k k (MvPolynomial ι k) S) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial ι k) S
  refine ⟨(Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).map h.equiv, fun i => ?_⟩
  simp only [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, IsBaseChange.equiv_tmul, one_smul,
    KaehlerDifferential.map_D]
  rfl

noncomputable def v928173 : Module.Basis ι S (KaehlerDifferential k S) :=
  (w781055 k ι S).choose

@[simp] theorem w554027 (i : ι) :
    v928173 k ι S i = KaehlerDifferential.D k S (v724479 k ι S i) :=
  (w781055 k ι S).choose_spec i

theorem w092722 : Module.Free S (KaehlerDifferential k S) :=
  Module.Free.of_basis (v928173 k ι S)

theorem w821920 [Finite ι] : Module.Finite S (KaehlerDifferential k S) :=
  Module.Finite.of_basis (v928173 k ι S)

theorem w266673 [Finite ι] :
    Module.FinitePresentation S (KaehlerDifferential k S) := by
  have : Module.Free S (KaehlerDifferential k S) := w092722 k ι S
  have : Module.Finite S (KaehlerDifferential k S) := w821920 k ι S
  apply Module.finitePresentation_of_projective

private noncomputable def w693501 (i : ι) (s : S) : S :=
  (v928173 k ι S).repr (KaehlerDifferential.D k S s) i

private theorem w748220 (i : ι) :
    ∀ x y : S, w693501 k ι S i (x + y) = w693501 k ι S i x + w693501 k ι S i y := by
  intro x y
  show (v928173 k ι S).repr (KaehlerDifferential.D k S (x + y)) i
      = (v928173 k ι S).repr (KaehlerDifferential.D k S x) i
        + (v928173 k ι S).repr (KaehlerDifferential.D k S y) i
  rw [map_add, map_add, Finsupp.add_apply]

private theorem w318863 (i : ι) :
    ∀ (c : k) (x : S),
      w693501 k ι S i (c • x) = (RingHom.id k) c • w693501 k ι S i x := by
  intro c x
  have h1 : c • x = algebraMap k S c * x := Algebra.smul_def c x
  have h2 : KaehlerDifferential.D k S (c • x)
      = algebraMap k S c • KaehlerDifferential.D k S x := by
    rw [h1, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  show (v928173 k ι S).repr (KaehlerDifferential.D k S (c • x)) i
      = c • (v928173 k ι S).repr (KaehlerDifferential.D k S x) i
  rw [h2, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]

private noncomputable def w766547 (i : ι) : S →ₗ[k] S where
  toFun := w693501 k ι S i
  map_add' := w748220 k ι S i
  map_smul' := w318863 k ι S i

private theorem w512916 (i : ι) :
    ∀ a b : S, w766547 k ι S i (a * b)
      = a • w766547 k ι S i b + b • w766547 k ι S i a := by
  intro a b
  have h : KaehlerDifferential.D k S (a * b)
      = a • KaehlerDifferential.D k S b + b • KaehlerDifferential.D k S a :=
    (KaehlerDifferential.D k S).leibniz a b
  have h2 : (v928173 k ι S).repr (KaehlerDifferential.D k S (a * b)) i
      = a * (v928173 k ι S).repr (KaehlerDifferential.D k S b) i
        + b * (v928173 k ι S).repr (KaehlerDifferential.D k S a) i := by
    rw [h, map_add, Finsupp.add_apply, LinearEquiv.map_smul, LinearEquiv.map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact h2

noncomputable def w175951 (i : ι) : Derivation k S S :=
  Derivation.mk' (w766547 k ι S i) (w512916 k ι S i)

theorem w329764 (i : ι) (s : S) :
    w175951 k ι S i s = (v928173 k ι S).repr (KaehlerDifferential.D k S s) i := rfl

@[simp] theorem w400839 [DecidableEq ι] (i j : ι) :
    w175951 k ι S i (v724479 k ι S j) = if i = j then (1 : S) else 0 := by
  rw [w329764, ← w554027 k ι S j, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem w486789 (i : ι) :
    w175951 k ι S i (v724479 k ι S i) = 1 := by
  rw [w329764, ← w554027 k ι S i, Module.Basis.repr_self,
    Finsupp.single_eq_same]

theorem w484034 (i j : ι) (h : i ≠ j) :
    w175951 k ι S i (v724479 k ι S j) = 0 := by
  classical
  rw [w400839 k ι S i j, if_neg h]

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem w562978 (c : ι → S) (f : ι → Derivation k S S)
    (s : S) (t : Finset ι) :
    (∑ i ∈ t, c i • f i) s = ∑ i ∈ t, c i * f i s := by
  induction t using Finset.cons_induction_on
  · simp
  · rename_i a u hu ih
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

theorem w515702 [Finite ι] :
    Submodule.span S (Set.range (w175951 k ι S)) = (⊤ : Submodule S (Derivation k S S)) := by
  obtain ⟨hι⟩ := nonempty_fintype ι
  refine Submodule.eq_top_iff'.mpr fun D => ?_
  have key : D = ∑ i : ι, D (v724479 k ι S i) • w175951 k ι S i := by
    ext s
    have h1 : ∑ i : ι, w175951 k ι S i s • KaehlerDifferential.D k S (v724479 k ι S i)
        = KaehlerDifferential.D k S s := by
      rw [← Module.Basis.sum_repr (v928173 k ι S) (KaehlerDifferential.D k S s)]
      exact Finset.sum_congr rfl fun i _ => by rw [w554027, w329764]
    have h2 : D.liftKaehlerDifferential
        (∑ i : ι, w175951 k ι S i s • KaehlerDifferential.D k S (v724479 k ι S i))
        = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by rw [h1]
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D] at h2
    rw [w562978, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [key]
  exact sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem w128283 [Fintype ι] (D : Derivation k S S) :
    D = ∑ i : ι, D (v724479 k ι S i) • w175951 k ι S i := by
  ext s
  have hsum : (∑ i : ι, D (v724479 k ι S i) • w175951 k ι S i) s
      = ∑ i : ι, D (v724479 k ι S i) * w175951 k ι S i s :=
    w562978 k ι S (fun i => D (v724479 k ι S i))
      (w175951 k ι S) s Finset.univ
  rw [hsum]
  have h1 : D s = D.liftKaehlerDifferential (KaehlerDifferential.D k S s) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
  have h2 : KaehlerDifferential.D k S s
      = ∑ i : ι, (v928173 k ι S).repr (KaehlerDifferential.D k S s) i
          • v928173 k ι S i :=
    ((v928173 k ι S).sum_repr (KaehlerDifferential.D k S s)).symm
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, w554027, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    ← w329764]
  exact mul_comm _ _

private theorem w748145 [Fintype ι] [DecidableEq ι] :
    ∃ b : Module.Basis ι S (Derivation k S S), ∀ i : ι, b i = w175951 k ι S i := by
  have hli : LinearIndependent S (w175951 k ι S) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h0 : (∑ i ∈ s, g i • w175951 k ι S i) (v724479 k ι S j) = 0 := by
      rw [hg]
      simp
    rw [w562978 k ι S g (w175951 k ι S)
      (v724479 k ι S j) s] at h0
    have key : ∑ i ∈ s, g i * w175951 k ι S i (v724479 k ι S j)
        = g j * w175951 k ι S j (v724479 k ι S j) := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro i _ hij
        rw [w484034 k ι S i j hij, mul_zero]
      · intro hj'
        exact absurd hj hj'
    rw [key, w486789, mul_one] at h0
    exact h0
  have w217862 : ⊤ ≤ Submodule.span S (Set.range (w175951 k ι S)) :=
    (w515702 k ι S).ge
  exact ⟨Module.Basis.mk hli w217862, fun i => Module.Basis.mk_apply hli w217862 i⟩

noncomputable def w026912 [Fintype ι] [DecidableEq ι] :
    Module.Basis ι S (Derivation k S S) :=
  (w748145 k ι S).choose

@[simp] theorem w872675 [Fintype ι] [DecidableEq ι] (i : ι) :
    w026912 k ι S i = w175951 k ι S i :=
  (w748145 k ι S).choose_spec i

theorem w550248 [Fintype ι] [DecidableEq ι] (D : Derivation k S S) (i : ι) :
    (w026912 k ι S).repr D i = D (v724479 k ι S i) := by
  have hD : D = ∑ j : ι, D (v724479 k ι S j) • w026912 k ι S j := by
    simp only [w872675]
    exact w128283 k ι S D
  conv_lhs => rw [hD]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Main

end w165449
end w947660
