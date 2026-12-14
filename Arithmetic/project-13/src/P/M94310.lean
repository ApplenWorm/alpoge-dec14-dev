import P.M27980
import P.M28245
import P.M65676
import P.M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466 w919496
open w357961.w075803.v232698 (v928440)

theorem w226685 {A : v746865} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : w927660.w903618 ℓ φ U U' ≤ w927660.w903618 ℓ φ' U U' :=
  ENNReal.toReal_mono (w927660.w479343 (A.w087250 ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.w895721 _ (w766543.w523943 h _))

theorem w071523 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ v928440 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem w857345 {A : v746865} (d : v622112 A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.v968609 U)
    (hU' : A.v968609 U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.w640768 ℓ U U' ≤ w628717 A q U U' := by
  have h : Real.log q * A.w640768 q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.w640768 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ U U' := by
    have h' := (w927660.w249673 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold w628717 w175802.w332695
  linarith

theorem w780119 {A : v746865} (d : v622112 A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.v968609 U) (hU' : A.v968609 U') :
    Real.log m * φ * rel U U' - w175802.w862484 A m φ U U' ≤ ∑ ℓ ∈ v928440 m,
        Real.log ℓ * A.w640768 ℓ U U' := by
  rw [sub_le_iff_le_add', w175802.w444469.w939353]
  simp only [w175802.w862484, ← Finset.sum_add_distrib, ← mul_add]
  exact w175802.w444469.w959417 fun ℓ =>
    w927660.w534037 ℓ d (w175802.w444469.w149522 hφ ℓ) hU hU'

theorem w721342 : w811975 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold w175802.w862484
    exact w175802.w444469.w959417 fun ℓ => w226685 ℓ (w175802.w444469.w149522 hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := w857345 d q hU hU' (w071523 hq)
    have hsup : w175802.w862484 A m φ (U ⊔ U') V ≤
        w175802.w862484 A m φ U V + w175802.w862484 A m φ U' V + ∑ ℓ ∈ v928440 m,
            Real.log ℓ * A.w640768 ℓ U U' := by
      simp only [w175802.w862484, ← Finset.sum_add_distrib, ← mul_add]
      exact w175802.w444469.w959417 fun ℓ =>
        w927660.w102578 ℓ d (w175802.w444469.w149522 hφ ℓ) hU hU' V
    have hinf : w175802.w862484 A m φ V (U ⊓ U') ≤
        w175802.w862484 A m φ V U + w175802.w862484 A m φ V U' + ∑ ℓ ∈ v928440 m,
            Real.log ℓ * A.w640768 ℓ U U' := by
      simp only [w175802.w862484, ← Finset.sum_add_distrib, ← mul_add]
      exact w175802.w444469.w959417 fun ℓ =>
        w927660.w003474 ℓ d (w175802.w444469.w149522 hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have w821279 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => v928440 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ w534591 => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 w534591)
    have hq' : q ∉ Finset.univ.biUnion fun f => v928440 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => w071523 (hq f)
    refine (Finset.sum_le_sum fun f _ => w780119 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion w821279]
    exact w857345 d q hU hU' hq'

end w439130.E.v307400
