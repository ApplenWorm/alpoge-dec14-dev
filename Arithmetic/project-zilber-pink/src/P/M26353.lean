import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev w341419 (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev w306469 (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem w291221 (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem w426040 (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem w653561 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem w541974 {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem w985968 (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem w923870 {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, w426040,
    w541974 h]
  exact ha

private theorem w874884 (S : FractionalIdeal (𝓞 K)⁰ K) (b : w306469 S) :
    ∃ p : w341419 S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨w418262, w055743⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact w055743
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [w426040] at hu
  refine ⟨(⟨(u : K) * b, w291221 S u w418262, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def w285347 (S : FractionalIdeal (𝓞 K)⁰ K) (p : w341419 S × (𝓞 K)ˣ) : w306469 S :=
  ⟨(p.2 : K) * p.1, w291221 S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (w653561 p.1.2.2)⟩

private def v399641 (S : FractionalIdeal (𝓞 K)⁰ K) (g : w306469 S → w341419 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : w341419 S × (𝓞 K)ˣ) :
    w306469 S × torsion K :=
  (w285347 S p, ⟨p.2⁻¹ * (g (w285347 S p)).2,
    w923870 (g (w285347 S p)).1.2.2 p.1.2.2 (hg (w285347 S p))⟩)

private def w198492 (S : FractionalIdeal (𝓞 K)⁰ K) (g : w306469 S → w341419 S × (𝓞 K)ˣ)
    (q : w306469 S × torsion K) : w341419 S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, w291221 S _ (g q.1).1.2.1, by
      rw [← w426040]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem w039445 (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem w438529 (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def v798633 (S : FractionalIdeal (𝓞 K)⁰ K) (g : w306469 S → w341419 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : w341419 S × (𝓞 K)ˣ ≃ w306469 S × torsion K where
  toFun := v399641 S g hg
  invFun := w198492 S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact w541974 (hg (w285347 S p))
    · exact w039445 p.2 (g (w285347 S p)).2
  right_inv q := by
    have h1 : w285347 S (w198492 S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [w985968, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (w198492 S g q).2⁻¹ * (g (w285347 S (w198492 S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact w438529 _ _

theorem w310128 (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using w874884 S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have w660186 : ∀ b : w306469 S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : w306469 S, F b
      = ∑' b : w306469 S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (w660186 b).symm
    _ = ∑' q : w306469 S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : w306469 S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : w341419 S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((v798633 S g hg).tsum_eq (fun q : w306469 S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : w341419 S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end w838313

end v648205
