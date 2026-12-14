import P.M12104
import P.M44989
import P.M86432
import P.M65676
import P.M78307
import P.M21700
import P.M22911

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w620020
open w357961 w357961.v746865 w903466
open w357961.w075803.v232698 (v928440)

private theorem w634788 {A : v746865} (d : v622112 A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.v968609 U) (hU' : A.v968609 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.w640768 ℓ U U' ≤ w695190 A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.w640768 ℓ U U' ≤ w683092.w945147 A U U' :=
    (w927660.w249673 d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold w695190
  linarith

private theorem w166451 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ v928440 m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem w780119 {A : v746865} (d : v622112 A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.v968609 U) (hU' : A.v968609 U') :
    Real.log m * φ * w919496.rel U U' - w683092.w996999 A m φ U U' ≤
      ∑ ℓ ∈ v928440 m, Real.log ℓ * A.w640768 ℓ U U' := by
  rw [sub_le_iff_le_add', w683092.w892853]
  simp only [w683092.w996999, ← Finset.sum_add_distrib, ← mul_add]
  exact w683092.w582265 fun ℓ =>
    w927660.w534037 ℓ d (w683092.w696349 hφ ℓ) hU hU'

theorem w082030 : w919065 := by
  intro A d q n S T hS hT
  refine ⟨by simpa using w634788 d q hS hT (Finset.notMem_empty q), ?_⟩
  have w795580 := d.v281426 hS hT
  have hb := mul_le_mul_of_nonneg_left (v746865.w746029 q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at w795580
  unfold w653858 w695190 w683092.w945147
  linarith

theorem w738696 : w184243 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact w683092.w582265 fun ℓ =>
      have w850072 := w683092.w696349 hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (w927660.w479343 (A.w087250 ℓ U).1.2.1 (w850072.trans hle') _)
        ((A.pl ℓ).T.w895721 _ (w766543.w523943 hle' _))
  · have hs := w634788 d q hU hU' (w166451 hq)
    have w850072 := w683092.w696349 (m := m) hφ
    have hsup : w683092.w996999 A m φ (U ⊔ U') V ≤ w683092.w996999 A m φ U V +
        w683092.w996999 A m φ U' V +
        ∑ ℓ ∈ v928440 m, Real.log ℓ * A.w640768 ℓ U U' := by
      simp only [w683092.w996999, ← Finset.sum_add_distrib, ← mul_add]
      exact w683092.w582265
          fun ℓ => w927660.w102578 ℓ d (w850072 ℓ) hU hU' V
    have hinf : w683092.w996999 A m φ V (U ⊓ U') ≤ w683092.w996999 A m φ V U +
        w683092.w996999 A m φ V U' +
        ∑ ℓ ∈ v928440 m, Real.log ℓ * A.w640768 ℓ U U' := by
      simp only [w683092.w996999, ← Finset.sum_add_distrib, ← mul_add]
      exact w683092.w582265
          fun ℓ => w927660.w003474 ℓ d (w850072 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have w821279 : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => v928440 (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ w534591 =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 w534591)
    have hq' : q ∉ Finset.univ.biUnion fun f => v928440 (m f) := by
      simpa using fun f => w166451 (hq f)
    refine (Finset.sum_le_sum fun f _ => w780119 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion w821279]
    exact w634788 d q hU hU' hq'

end w403962.w620020
