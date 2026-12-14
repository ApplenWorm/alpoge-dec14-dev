import P.M82706

noncomputable section
namespace w439130.w893729.w052580.w345655
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma v361618 (w330382 : w654132) (A : Subalgebra E K) (hA : w967832 A) (δ : K → K) (m : ℕ) (φ : K)
    (H : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → ∃ a ∈ A, δ a ≠ 0 ∧ φ * ((δ a) ^ m)⁻¹ ∈ W) :
    φ ∈ Submodule.span A (Set.range fun a : A => δ a ^ m) := by
  have := hA.w535623
  have := hA.fraction
  set M := Submodule.span A (Set.range fun a : A => δ a ^ m) with hM
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A K φ)
  have hI : ∀ x : A, x ∈ I ↔ x • φ ∈ M := fun x => Iff.rfl
  have hw : ∀ (a : K) (ha : a ∈ A) (x : A), x • δ a ^ m ∈ M := fun a ha x =>
    M.smul_mem x (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
  have w239453 : ∀ (x : A) (y : K), x • y = (x : K) * y := fun x y => rfl
  suffices h1 : (1 : A) ∈ I by simpa using (hI 1).1 h1
  by_contra w713276
  have w439702 : I ≠ ⊤ := fun h => w713276 (h ▸ Submodule.mem_top)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I w439702
  obtain ⟨a0, ha0, w143689, -⟩ := H ⊤ (fun _ _ => trivial)
  have hw0 : δ a0 ^ m ≠ 0 := pow_ne_zero _ w143689
  obtain ⟨y, s, w192116, hs⟩ := IsFractionRing.div_surjective (A := A) (φ * (δ a0 ^ m)⁻¹)
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero w192116
  have hsK : (s : K) ≠ 0 := by
    intro h; apply hs0; exact Subtype.ext h
  have w939158 : s ∈ I := by
    rw [hI, w239453]
    have : (s : K) * φ = (y : K) * δ a0 ^ m := by
      have e : algebraMap A K y / algebraMap A K s = φ * (δ a0 ^ m)⁻¹ := hs
      have e2 : (algebraMap A K y : K) = y := rfl
      have w694113 : (algebraMap A K s : K) = s := rfl
      rw [e2, w694113] at e
      field_simp at e
      linear_combination -e
    rw [this, ← w239453]
    exact hw _ ha0 y
  have w944744 : 𝔪 ≠ ⊥ := by
    intro h; rw [h] at hle; exact hs0 ((Submodule.mem_bot A).1 (hle w939158))
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨𝔪, hmax.isPrime, w944744⟩
  let W := (v.valuation K).valuationSubring
  have w456188 : (A : Set K) ⊆ W := by
    intro x hx
    show x ∈ (v.valuation K).valuationSubring
    rw [Valuation.mem_valuationSubring_iff]
    exact v.valuation_le_one ⟨x, hx⟩
  obtain ⟨a, ha, hda, hW⟩ := H W w456188
  obtain ⟨s', w066598, w559941, w891945⟩ := ((w330382 K A.toSubring hA.w535623 hA.fraction).2.2 W w456188).1 _ hW
  have w531874 : (⟨s', w066598⟩ : A) ∈ I := by
    rw [hI, w239453]
    have : s' * φ = (s' * (φ * (δ a ^ m)⁻¹)) * δ a ^ m := by
      field_simp
    rw [show ((⟨s', w066598⟩ : A) : K) = s' from rfl, this]
    exact hw _ ha ⟨_, w891945⟩
  have hmem : (⟨s', w066598⟩ : A) ∈ v.asIdeal := hle w531874
  have hlt : v.valuation K s' < 1 := (v.valuation_lt_one_iff_mem ⟨s', w066598⟩).2 hmem
  have w210297 : s' ∈ W := w456188 w066598
  have hunit : IsUnit (⟨s', w210297⟩ : W) := (W.valuation_eq_one_iff ⟨s', w210297⟩).2 w559941
  have w782775 : s' ≠ 0 := by
    intro h; rw [h, map_zero] at w559941; exact zero_ne_one w559941
  have hinv : s'⁻¹ ∈ W := by
    obtain ⟨u, hu⟩ := hunit
    have : ((u⁻¹ : Wˣ) : W) * (⟨s', w210297⟩ : W) = 1 := by rw [← hu]; exact u.inv_mul
    have e : (((u⁻¹ : Wˣ) : W) : K) = s'⁻¹ := by
      have h3 : (((u⁻¹ : Wˣ) : W) : K) * s' = 1 := congrArg (fun x : W => (x : K)) this
      exact eq_inv_of_mul_eq_one_left h3
    rw [← e]; exact ((u⁻¹ : Wˣ) : W).2
  have w399561 : v.valuation K s'⁻¹ ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hinv
  have : v.valuation K s' * v.valuation K s'⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ w782775, map_one]
  have h2 : v.valuation K s' * v.valuation K s'⁻¹ < 1 :=
    lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left w399561 (zero_le : 0 ≤ v.valuation K s')) hlt
  exact (ne_of_lt h2) this

lemma w193802 (m : ℕ) (c : K) (ω : Ω[K⁄E]) : v440608 E m (c • ω) = c ^ m • v440608 E m ω := by
  unfold v440608
  rw [(PiTensorProduct.tprod K).map_smul_univ (fun _ => c) (fun _ => ω), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end w439130.w893729.w052580.w345655
