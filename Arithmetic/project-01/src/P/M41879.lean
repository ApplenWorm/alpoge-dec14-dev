module
public import P.M00354
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace w439130.w611278.v100749

open MvPolynomial TensorProduct

universe u

section Transport

variable {C R R' M A : Type*} [LinearOrder C] [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A]

private lemma w218273 (g : M →+ A) {f : Module.End R M} {b : A}
    (h : ∀ z, g (f z) = b * g z) (n : ℕ) (z : M) : g ((f ^ n) z) = b ^ n * g z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', mul_assoc]

private lemma w909493 (g : M →+ A) {y : C → Module.End R M} {a : C → A}
    (h : ∀ c z, g (y c z) = a c * g z) (I : Finset C) (z : M) :
    g (w540970 y I z) = (∏ c ∈ I, a c) * g z := by
  have key : ∀ l : List C, g ((l.map y).prod z) = (l.map a).prod * g z := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => simp [Module.End.mul_apply, h, ih, mul_assoc]
  rw [w540970, key, (List.Perm.map a (I.sort_perm_toList _)).prod_eq, Finset.prod_map_toList]

private lemma w717798 (g : M →+ A) {y : C → Module.End R M} {a : C → A}
    (h : ∀ c z, g (y c z) = a c * g z) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (w587209 y N c J) =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (a j ^ N * g (c (J.erase j))) := by
  simp [w587209, w218273 g (h _)]

end Transport

section Abstract

variable {C R R' M A ν : Type*} [LinearOrder C] [Finite C] [CommRing R] [AddCommGroup M]
  [Module R M] [CommRing A] [CommRing R'] [Algebra R' A]

omit [Finite C] in
private lemma w929099 (a : C → A) (N k : ℕ) (b : Finset C → A) (I : Finset C) :
    (∏ c ∈ I, a c) ^ k *
        ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card • (a j ^ N * b (I.erase j)) =
      ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (a j ^ (N + k) * ((∏ c ∈ I.erase j, a c) ^ k * b (I.erase j))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase I a hj, mul_smul_comm]
  ring_nf

omit [Finite C] in
private lemma w602102 (a : C → A) (I : Finset C) (n : ℕ) (z : A) :
    (w540970 (fun c => LinearMap.mulLeft R' (a c)) I ^ n) z = (∏ c ∈ I, a c) ^ n * z :=
  w218273 (AddMonoidHom.id A) (w909493 (AddMonoidHom.id A) (fun _ _ => rfl) I) n z

omit [Finite C] in
private lemma w021353 (a : C → A) (N : ℕ) (b : Finset C → A) (J : Finset C) :
    w587209 (fun c => LinearMap.mulLeft R' (a c)) N b J =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (a j ^ N * b (J.erase j)) :=
  w717798 (AddMonoidHom.id A) (fun _ _ => rfl) N b J

private theorem w698709 (y : C → Module.End R M) (ℳ : ℕ → Submodule R M) (a : C → A)
    (ℳ' : ℕ → Submodule R' A) (e : M ≃+ (ν →₀ A)) (hy : ∀ c z i, e (y c z) i = a c * e z i)
    (w348815 : ∀ d z, z ∈ ℳ d ↔ ∀ i, e z i ∈ ℳ' d)
    (w203956 : ∀ K k d z, z ∈ ℳ' d → (∏ c ∈ K, a c) ^ k * z ∈ ℳ' (d + K.card * k)) (q m : ℕ)
    (h : w712523 (fun c => LinearMap.mulLeft R' (a c)) ℳ' q m) : w712523 y ℳ q m := by
  classical
  have := Fintype.ofFinite C
  intro N c hc hcyc
  let g : ν → M →+ A := fun i => (Finsupp.applyAddHom i).comp e.toAddMonoidHom
  have hg : ∀ i c z, g i (y c z) = a c * g i z := fun i c z => hy c z i
  have key : ∀ i, ∃ (N' : ℕ) (b : Finset C → A),
      (∀ I, I.card + 1 = q → b I ∈ ℳ' (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (∏ c ∈ I, a c) ^ N' * e (c I) i =
        ∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card • (a j ^ (N + N') * b (I.erase j)) := by
    intro i
    obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e (c I) i) (fun I hI => (w348815 _ _).1 (hc I hI) i)
      fun J w513829 => by
        obtain ⟨N', hN'⟩ := hcyc J w513829
        refine ⟨N', ?_⟩
        have := congrArg (g i) hN'
        rw [w218273 (g i) (w909493 (g i) (hg i) J), w717798 (g i) (hg i),
          map_zero] at this
        rw [w602102, w021353]
        simpa [g] using this
    refine ⟨N', b, hb, fun I hI => ?_⟩
    have := hcb I hI
    rw [w602102, w021353] at this
    simpa using this
  choose w539071 bi w521748 hi using key
  set s : Finset ν := Finset.univ.biUnion fun I => (e (c I)).support
  obtain ⟨N', hN'⟩ : ∃ N', ∀ j ∈ s, ∃ t, N' = w539071 j + t :=
    ⟨s.sup w539071, fun j hj => Nat.exists_eq_add_of_le (Finset.le_sup hj)⟩
  set f : ν → Finset C → A := fun i K => (∏ c ∈ K, a c) ^ (N' - w539071 i) * bi i K
  have hb : ∀ K j, e (e.symm (∑ i ∈ s, Finsupp.single i (f i K))) j = if j ∈ s then f j K else 0 :=
    fun K j => by simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨N', fun K => e.symm (∑ i ∈ s, Finsupp.single i (f i K)), fun K hK => (w348815 _ _).2
    fun j => ?_, fun I hI => e.injective (Finsupp.ext fun j => ?_)⟩
  · rw [hb]
    split_ifs with hj
    · obtain ⟨t, ht⟩ := hN' j hj
      have := w203956 K t _ _ (w521748 j K hK)
      simp only [f, ht, Nat.add_sub_cancel_left]
      convert this using 2
      ring
    · exact zero_mem _
  · change g j _ = g j _
    rw [w218273 (g j) (w909493 (g j) (hg j) I), w717798 (g j) (hg j)]
    simp only [g, AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.applyAddHom_apply,
      AddEquiv.coe_toAddMonoidHom, hb]
    by_cases hj : j ∈ s
    · obtain ⟨t, ht⟩ := hN' j hj
      simp only [hj, ite_true, f, ht, Nat.add_sub_cancel_left]
      rw [pow_add, mul_comm (_ ^ w539071 j), mul_assoc, hi j I hI, w929099, add_assoc]
    · have : e (c I) j = 0 := Finsupp.notMem_support_iff.mp fun hm =>
        hj (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, hm⟩)
      simp [hj, this]

end Abstract

section BaseChange

variable {ι B B' ν : Type u} [CommRing B] [CommRing B'] [Algebra B B'] [DecidableEq ν]
  (𝔞 : Ideal (MvPolynomial ι B))

private def w996682 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] B' ≃+*
      MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B')) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B B' _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ B').toRingEquiv.trans
        (algebraTensorAlgEquiv B B').toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma w571059 (p : MvPolynomial ι B) (b : B') :
    w996682 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B B') p) := by
  simp [w996682]

private def w417644 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (ν →₀ B') ≃+
      (ν →₀ MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B'))) :=
  (finsuppRight B B (MvPolynomial ι B ⧸ 𝔞) B' ν).toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (w996682 𝔞).toAddEquiv)

private lemma w597935 (p : MvPolynomial ι B) (f : ν →₀ B') (i : ν) :
    w417644 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) i =
      Ideal.Quotient.mk _ (f i • MvPolynomial.map (algebraMap B B') p) := by
  simp [w417644, w571059]

private lemma w390555 (c : ι) (z) (i : ν) :
    w417644 𝔞 (w266051 𝔞 (ν →₀ B') c z) i =
      Ideal.Quotient.mk _ (X c) * w417644 𝔞 z i := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [w266051, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← map_mul,
      w597935]
    rw [map_mul, map_X, mul_smul_comm]
  | add z w hz hw => simp_all [mul_add]

private lemma w416155 (d : ℕ) (z) :
    z ∈ w058857 𝔞 (ν →₀ B') d ↔ ∀ i, w417644 𝔞 z i ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B B')
      refine ⟨⟨f i • MvPolynomial.map (algebraMap B B') s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [w597935]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · intro h
    have hmono : ∀ i (μ : ι →₀ ℕ) (b : B'), μ.degree = d →
        (w417644 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) ∈
          w058857 𝔞 (ν →₀ B') d := by
      intro i μ b hμ
      have : (w417644 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single i b := by
        rw [AddEquiv.symm_apply_eq]
        ext j
        by_cases hj : i = j <;>
          simp [w597935, hj, smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single i b, by simp⟩
    rw [← (w417644 𝔞).symm_apply_apply z, ← (w417644 𝔞 z).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨⟨s, hs⟩, w671154⟩ := h i
    rw [← w671154, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, s.as_sum, map_sum,
      Finsupp.single_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono i μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

private lemma w312738 {𝔟 : Ideal (MvPolynomial ι B')} (K : Finset ι) (k d : ℕ)
    {z : MvPolynomial ι B' ⧸ 𝔟}
    (hz : z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' 𝔟).toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype)) :
    (∏ c ∈ K, Ideal.Quotient.mk 𝔟 (X c)) ^ k * z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' 𝔟).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' (d + K.card * k)).subtype) := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := hz
  have hK : ((∏ c ∈ K, X c) ^ k : MvPolynomial ι B').IsHomogeneous (K.card * k) := by
    simpa using (IsHomogeneous.prod K _ (fun _ => 1) fun c _ => isHomogeneous_X B' c).pow k
  refine ⟨⟨(∏ c ∈ K, X c) ^ k * s, ?_⟩, by simp⟩
  rw [mem_homogeneousSubmodule, add_comm]
  exact hK.mul ((mem_homogeneousSubmodule _ _).1 hs)

end BaseChange

theorem w485726 : w367856.{u} := by
  classical
  intro ι B B' ν _ _ _ _ _ 𝔞 q m h
  exact w698709 _ _ _ _ (w417644 𝔞)
    (w390555 𝔞) (w416155 𝔞)
    (fun K k d _ => w312738 K k d) q m h


end w439130.w611278.v100749
