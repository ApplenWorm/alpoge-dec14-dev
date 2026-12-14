import Mathlib
import P.M51919
import P.M45720

namespace v648205

namespace w507089

namespace w836705

namespace v349236

namespace w938644

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w197037 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, w852336⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [w852336, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩

private noncomputable def v482476 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (w197037 Q hQ k y hy).unit

private lemma w031284 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((v482476 Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _

private lemma v153612 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ w186004 M Q 0) :
    ∃ w037897 : 𝓞 M × 𝓞 M, w037897.1 ∉ Q ∧ w037897.2 ∉ Q ∧ (a : M) * (w037897.2 : M) = (w037897.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (w306059 (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩

private noncomputable def w674535 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ w186004 M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  v482476 Q hQ k (Classical.choose (v153612 Q hQ a ha)).1
      (Classical.choose_spec (v153612 Q hQ a ha)).1 /
    v482476 Q hQ k (Classical.choose (v153612 Q hQ a ha)).2
      (Classical.choose_spec (v153612 Q hQ a ha)).2.1

private lemma w590012 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ w186004 M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    w674535 Q hQ k a ha = v482476 Q hQ k x hx / v482476 Q hQ k y hy := by
  unfold w674535
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (v153612 Q hQ a ha)
  set x0 := (Classical.choose (v153612 Q hQ a ha)).1
  set w253539 := (Classical.choose (v153612 Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, w031284, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (w253539 : M)
  rw [← h0, ← h]
  ring

private noncomputable def w534704 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    w186004 M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := w674535 Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [w590012 Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := v153612 Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := v153612 Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have w315725 : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : w186004 M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show w674535 Q hQ k (a * b).1 (a * b).2 = w674535 Q hQ k a.1 a.2 * w674535 Q hQ k b.1 b.2
    rw [w590012 Q hQ k _ _ (x * x') (y * y') hxx w315725 hab, w590012 Q hQ k _ _ x y hx hy h,
      w590012 Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [w031284]

private lemma w700285 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (w534704 Q hQ k).ker = (w186004 M Q k).subgroupOf (w186004 M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change w674535 Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := v153612 Q hQ a.1 a.2
    rw [w590012 Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [w031284, w031284, Ideal.Quotient.eq] at h2
    exact (w306059 (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (w306059 (K := M) Q k a.1).mp h1
    rw [w590012 Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [w031284, w031284, Ideal.Quotient.eq]
    exact hxy

private lemma w365487 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (w186004 M Q k).relIndex (w186004 M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← w700285 Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem w942455 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), w186004 M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), w186004 M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (w365487 Q.1 Q.2.1 k)

end w938644

end v349236

end w836705

end w507089

end v648205
