module
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

namespace w387988.v622112

open NumberField

private theorem w815929 {l n : ℕ} (hl : l.Prime) (hn : n ≠ 0) :
    IsLocalRing (ZMod (l ^ n)) := by
  have : Fact (1 < l ^ n) := ⟨Nat.one_lt_pow hn hl.one_lt⟩
  have : Fact l.Prime := ⟨hl⟩
  let f : ZMod (l ^ n) →+* ZMod l := ZMod.castHom (dvd_pow_self l hn) (ZMod l)
  have key : ∀ b : ZMod (l ^ n), f b ≠ 0 → IsUnit b := by
    intro b hb
    rw [← ZMod.natCast_zmod_val b, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right n (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_))
    intro hd
    apply hb
    rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hd
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : f a = 0
  · right
    apply key
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (key a h)

private theorem w241476 {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] {e : M →ₗ[R] M} (he : IsIdempotentElem e) :
    Module.Projective R (LinearMap.range e) := by
  refine Module.Projective.of_split (LinearMap.range e).subtype e.rangeRestrict ?_
  ext ⟨y, hy⟩
  simp [(LinearMap.IsIdempotentElem.isProj_range e he).map_id y hy]

private theorem w510233 {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] {e : M →ₗ[R] M} (he : IsIdempotentElem e) :
    Module.Projective R (LinearMap.ker e) := by
  have hmem : ∀ y, (LinearMap.id - e : M →ₗ[R] M) y ∈ LinearMap.ker e := fun y => by
    have h := LinearMap.congr_fun he.eq y
    rw [Module.End.mul_apply] at h
    simp [h]
  refine Module.Projective.of_split (LinearMap.ker e).subtype
    (LinearMap.codRestrict (LinearMap.ker e) (LinearMap.id - e : M →ₗ[R] M) hmem) ?_
  ext ⟨y, hy⟩
  simp [LinearMap.mem_ker.mp hy]

private theorem w229158 {O ι : Type*} [CommRing O] [Fintype ι] (b : Module.Basis ι ℤ O)
    (m : ℕ) (o : O) : o ∈ Ideal.span {(m : O)} ↔ ∀ i, ((b.repr o i : ℤ) : ZMod m) = 0 := by
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h i
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp h
    have hz : z * (m : O) = (m : ℤ) • z := by simp [zsmul_eq_mul, mul_comm]
    rw [hz, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    refine Ideal.mem_span_singleton'.mpr ⟨∑ i, c i • b i, ?_⟩
    conv_rhs => rw [← b.sum_repr o]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i]
    simp only [zsmul_eq_mul]
    push_cast
    ring

theorem w602297 {F : Type*} [Field F] [NumberField F] {l n : ℕ}
    (hl : l.Prime) {I J : Ideal (𝓞 F)} (hIJ : I * J = Ideal.span {((l ^ n : ℕ) : 𝓞 F)})
    {x : 𝓞 F} (hxJ : x ∈ J) (hxI : x - 1 ∈ I) {r : ℕ} (hr : Ideal.absNorm I = (l ^ n) ^ r) :
    Algebra.trace ℤ (𝓞 F) x ≡ r [ZMOD ((l ^ n : ℕ) : ℤ)] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Int.modEq_one]
  classical
  have w304552 : 2 ≤ l ^ n := Nat.one_lt_pow hn.ne' hl.one_lt
  have : Fact (1 < l ^ n) := ⟨w304552⟩
  have := w815929 hl hn.ne'
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  let φ : 𝓞 F →+ (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod (l ^ n)) :=
    { toFun := fun o i => ((b.repr o i : ℤ) : ZMod (l ^ n))
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have w441061 : ∀ o, φ o = 0 ↔ o ∈ Ideal.span {((l ^ n : ℕ) : 𝓞 F)} := fun o => by
    rw [w229158 b, funext_iff]
    rfl
  have hφ : Function.Surjective φ := by
    intro v
    choose c hc using fun i => ZMod.intCast_surjective (v i)
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
    ext i
    simp [φ, hc]
  let A := (Algebra.leftMulMatrix b x).map (Int.castRingHom (ZMod (l ^ n)))
  let e := Matrix.toLin' A
  have he : ∀ o, e (φ o) = φ (x * o) := by
    intro o
    ext i
    simp only [e, A, Matrix.toLin'_apply]
    show _ = ((b.repr (x * o) i : ℤ) : ZMod (l ^ n))
    rw [← Algebra.leftMulMatrix_mulVec_repr b x o]
    exact (RingHom.map_mulVec (Int.castRingHom (ZMod (l ^ n))) _ _ i).symm
  have hsq : x * (x - 1) ∈ Ideal.span {((l ^ n : ℕ) : 𝓞 F)} := by
    rw [← hIJ, mul_comm I J]
    exact Ideal.mul_mem_mul hxJ hxI
  have w094532 : IsIdempotentElem e := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨o, rfl⟩ := hφ v
    rw [Module.End.mul_apply, he, he, ← sub_eq_zero, ← map_sub, w441061]
    have h : x * (x * o) - x * o = x * (x - 1) * o := by ring
    rw [h]
    exact Ideal.mul_mem_right _ _ hsq
  have w183119 : ∀ o, φ (x * o) = 0 ↔ o ∈ I := fun o => by
    rw [w441061]
    constructor
    · intro h
      have h' : x * o ∈ I * J := by rwa [hIJ]
      have h1 : x * o ∈ I := (Ideal.mul_le_left : I * J ≤ I) h'
      have h2 : (x - 1) * o ∈ I := I.mul_mem_right o hxI
      have h3 := I.sub_mem h1 h2
      rwa [show x * o - (x - 1) * o = o by ring] at h3
    · intro h
      rw [← hIJ, mul_comm I J]
      exact Ideal.mul_mem_mul hxJ h
  have hcard : Nat.card (LinearMap.range e) = (l ^ n) ^ r := by
    rw [← hr, Ideal.absNorm_apply, Submodule.cardQuot]
    have hk : Submodule.toAddSubgroup I = (e.toAddMonoidHom.comp φ).ker := by
      ext o
      simp [he, w183119]
    rw [hk, AddSubgroup.index_ker]
    have hr' : (e.toAddMonoidHom.comp φ).range = (LinearMap.range e).toAddSubgroup := by
      ext v
      constructor
      · rintro ⟨o, rfl⟩
        exact LinearMap.mem_range_self e (φ o)
      · rintro ⟨w, rfl⟩
        obtain ⟨o, rfl⟩ := hφ w
        exact ⟨o, rfl⟩
    rw [hr']
    rfl
  have := w241476 w094532
  have := w510233 w094532
  have : Module.Free (ZMod (l ^ n)) (LinearMap.range e) := Module.free_of_flat_of_isLocalRing
  have : Module.Free (ZMod (l ^ n)) (LinearMap.ker e) := Module.free_of_flat_of_isLocalRing
  have w592256 : LinearMap.trace (ZMod (l ^ n)) _ e =
      (Module.finrank (ZMod (l ^ n)) (LinearMap.range e) : ZMod (l ^ n)) :=
    (LinearMap.IsIdempotentElem.isProj_range e w094532).trace
  have hfin : Module.finrank (ZMod (l ^ n)) (LinearMap.range e) = r := by
    apply Nat.pow_right_injective w304552
    let c := Module.Free.chooseBasis (ZMod (l ^ n)) (LinearMap.range e)
    simp only
    rw [← hcard, Nat.card_congr c.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Module.finrank_eq_card_chooseBasisIndex]
  have hA : ((Matrix.trace (Algebra.leftMulMatrix b x) : ℤ) : ZMod (l ^ n)) = Matrix.trace A :=
    AddMonoidHom.map_trace (Int.castRingHom (ZMod (l ^ n))) _
  rw [← ZMod.intCast_eq_intCast_iff, Algebra.trace_eq_matrix_trace b x, hA,
    ← Matrix.trace_toLin'_eq, w592256, hfin]
  simp

end w387988.v622112
