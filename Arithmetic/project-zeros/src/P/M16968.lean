import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M71685
import P.M38374
import P.M27748
import P.M70874
import P.M15558
import P.M00739
import P.M52720
import P.M68893
import P.M26586
import P.M55820
import P.M54757
import P.M05516
import P.M93762
import P.M64380
import P.M04071
import P.M86045
import P.M28534
import P.M99723
import P.M47437
import P.M73752
import P.M61213

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem w413905 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem w855699 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem w235795 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact w413905 p (hS p hp)

private theorem w565960 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (w223195 K n ⊔ w728110 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (w223195 K n ⊔ w728110 K S k).index
      ≤ ∏ p ∈ S, (w223195 K n ⊔ w507089.w836705.w186004 K p k).index := w516075 n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (w647300 hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, w208118 n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem w460569 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : w043154 K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (w744651 : Finset (Ideal (𝓞 K)))
    (w404670 : ∀ q ∈ w744651, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ w744651, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ w507089.w988379 K L p ∧ c.toFun p = ψ (w507089.v254319 K L p) := by
  classical
  have w143865 : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := w812139 hn hζ
  have hemp : ∀ A : Finset {v : InfinitePlace K // v.IsReal}, A = ∅ := by
    intro A
    ext v
    exact iff_of_false (fun _ => not_isReal_iff_isComplex.mpr (hcx v.1) v.2)
      (Finset.notMem_empty v)
  have hr1 : nrRealPlaces K = 0 := by
    rw [nrRealPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun v => not_isReal_iff_isComplex.mpr (hcx v.1) v.2⟩
  have hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨S, w696182, w898539, hSn, w117785, w005232⟩ := w463393 c.modulus c.w980209 n (by omega) w744651
    (fun q hq => ⟨(w404670 q hq).2.1, (w404670 q hq).2.2⟩)
  obtain ⟨k₁, w299171⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (w223195 K n ⊔ w728110 K S k).subgroupOf (w507089.w836705.w066961 K S) =
      (w223195 K n).subgroupOf (w507089.w836705.w066961 K S) := by
    intro k hk
    have hC := w512313 hn hζ S w696182 w005232 hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have w613953 : ∀ k, k₁ ≤ k → (w223195 K n ⊔ w728110 K S k).index ≠ 0 := fun k hk =>
    w632105 w143865 hζ S w696182 k (fun p hp => by have := hk₁ k hk p hp; omega)
  have w014067 : ∀ k, k₁ ≤ k →
      (w223195 K n ⊔ w728110 K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    w565960 w143865 hζ S w696182 hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (w306585 K n S k).index *
      ((w223195 K n).subgroupOf (w507089.w836705.w066961 K S)).index =
        (w223195 K n ⊔ w728110 K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact w447027 _ _
  have hfin : ((w223195 K n).subgroupOf (w507089.w836705.w066961 K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact w613953 k₁ le_rfl h.symm
  obtain ⟨F, w165002, w963781, w080521⟩ := w295323 hn hζ S w696182
  have w800715 : n ^ (S.card + nrComplexPlaces K) ≤
      ((w223195 K n).subgroupOf (w507089.w836705.w066961 K S)).index :=
    w165002.trans (w065281 _ _ hfin F w963781 w080521)
  obtain ⟨G₀, w085206, w779869⟩ :=
    w917540 (w223195 K n) (w507089.w836705.w066961 K S) hfin
  obtain ⟨L, fL, w663594, w529758, w275548, w246793⟩ := w595574 w143865 hζ G₀
  obtain ⟨hab, w462571⟩ := w338026 w143865 hζ w246793
  have w444168 : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ w507089.w988379 K L p := by
    intro p hp hpS
    refine w284870 w143865 hζ w246793 p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := w085206 u hu
    simp only [w507089.w836705.w066961, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have w795580 : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine w800715.trans ?_
    rw [← w779869]
    exact w458938 w143865 hζ w246793
  have w192676 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (w636409.w043416 w302545 χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact w444168 p hp hpS (w283224 hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, w507089.w836705.v490912 K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ w636409.w203552 K L, w507089.w836705.v490912 K (w636409.w043416 w302545 χ).modulus p :=
    ⟨_, rfl⟩
  have w416168 : k₁ ≤ k := by omega
  have w860707 : ∀ p ∈ S, w507089.w836705.v490912 K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => w507089.w836705.v490912 K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have w452563 : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      w507089.w836705.v490912 K (w636409.w043416 w302545 χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ w636409.w203552 K L := by simp [w636409.w203552]
    have h1 := Finset.single_le_sum
      (f := fun χ => w507089.w836705.v490912 K (w636409.w043416 w302545 χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ w636409.w203552 K L,
      w507089.w836705.v490912 K (w636409.w043416 w302545 χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := w482423 n S k w696182 w005232
  have w759951 : (w306585 K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k w416168
    rw [h0, zero_mul] at h
    exact w613953 k w416168 h.symm
  have w227398 : (w306585 K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k w416168
    have h2 := w014067 k w416168
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos w143865 _
    have h3 : (w306585 K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (w306585 K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (w306585 K n S k).index * ((w223195 K n).subgroupOf (w507089.w836705.w066961 K S)).index :=
            Nat.mul_le_mul_left _ w800715
        _ = (w223195 K n ⊔ w728110 K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ w306585 K n S k) := Nat.finite_of_card_ne_zero w759951
  have w216844 : Nat.card (Kˣ ⧸ w306585 K n S k) ≤ Nat.card Gal(L/K) := w227398.trans w795580
  obtain ⟨w178794, w103763⟩ := w736489 n S k w696182 w005232 c (hemp _) w898539 w860707 hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ w306585 K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ w306585 K n S k, w281100 K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        w691864 K S I → (θ (ρ' I) : ℂ) = (w636409.w043416 w302545 χ).toFun I :=
    fun χ => w736489 n S k w696182 w005232 _ (hemp _) (w192676 χ) (w452563 χ)
      (fun I hI hcop => w066837 w462571 χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ w691864 K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((w855699 S w696182 p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, w413905 p hp⟩
    rwa [hp.eq_of_le (w696182 q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine w037997 hab χ χ' (∏ q ∈ S, q) (w235795 S w696182) ?_
    intro p hp hpa w092302
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← w381156 hab χ p hp w092302,
      ← w381156 hab χ' p hp w092302, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := v309861 hab Θ hinj w216844 w178794
  refine ⟨L, fL, w663594, w529758, w275548, hab, ψ, ∏ q ∈ S, q, w235795 S w696182, ?_, ?_⟩
  · intro q hq hle
    exact w117785 q hq ((w855699 S w696182 q (w404670 q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have w092302 := w444168 p hp hnS
    refine ⟨w092302, ?_⟩
    rw [← w103763 ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      w381156 hab ψ p hp w092302]

end

end v648205.w538264.w107924
