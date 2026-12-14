import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M36764
import P.M54338
import P.M45720
import P.M27301
import P.M93924
import P.M28924
import P.M47029
import P.M79964

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w246047 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (w940010 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ w186004 K q 0 := by
  obtain ⟨t, htA, w710418⟩ := Set.not_subset.mp hA
  have w178899 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp w178899
  have w477261 : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' w477261
  have w708448 : u ∉ q := by
    intro w708448
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr w708448)
    rcases (hq.mul_le).mp h1 with h | h
    · exact w710418 ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [w306059 q 0 a]
  refine ⟨u, t, w708448, w710418, ?_, by simp⟩
  have w657856 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ w657856
  rw [hu', ← w940010]
  ring

private lemma w829590 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw

private lemma w680735 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = w575179 S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold w575179
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma w170270 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, w513829, w941490⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at w513829
  have w271607 : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J w513829.1
  have w347069 : J.IsMaximal := (Ideal.isPrime_of_prime w271607).isMaximal w271607.ne_zero
  rw [← w347069.eq_of_le hq.ne_top w941490]
  exact not_not.mp w513829.2

private lemma w720619 (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ v490912 K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (v490912 K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold v490912
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma w654001 (w986635 w419095 Rx w542467 sα sβ n1 m1 w570428 w066881 w697783 w375998 w214665 w387692 : Ideal (𝓞 K))
    (hrel : sα * w697783 * w986635 = sβ * w375998 * w419095) (h1 : n1 * w697783 = m1 * w214665) (h2 : w570428 * w375998 = w066881 * w387692) :
    w986635 * Rx * sα * m1 * w570428 * (w542467 * w214665) * (w697783 * w375998) =
      w419095 * w542467 * sβ * n1 * w066881 * (Rx * w387692) * (w697783 * w375998) := by
  calc w986635 * Rx * sα * m1 * w570428 * (w542467 * w214665) * (w697783 * w375998)
        = (sα * w697783 * w986635) * (w570428 * w375998) * (Rx * w542467 * m1 * w214665) := by ring
    _ = (sβ * w375998 * w419095) * (w066881 * w387692) * (Rx * w542467 * m1 * w214665) := by rw [hrel, h2]
    _ = (m1 * w214665) * (sβ * w375998 * w419095 * w066881 * w387692 * Rx * w542467) := by ring
    _ = (n1 * w697783) * (sβ * w375998 * w419095 * w066881 * w387692 * Rx * w542467) := by rw [h1]
    _ = w419095 * w542467 * sβ * n1 * w066881 * (Rx * w387692) * (w697783 * w375998) := by ring

theorem w525795 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : w853607 M fun Q => Q.under (𝓞 K) ∈ T) :
    (w375808 K M (T ∪ v928440 K m) (v490912 K m) ⊔ w066961 K (T ∪ v928440 K m)).index ≤
      w618426 K M m := by
  classical
  have hS : v928440 K m ⊆ T ∪ v928440 K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := w411662 (M := M) m hm (T ∪ v928440 K m) hS
  have hpos := w036755 (M := M) m hm
  have hfin : Finite (v043024.w471688 K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [v043024.w619487]
    exact hpos.ne'
  have w441061 : Φ.ker.index ≤ w618426 K M m := by
    rw [Subgroup.index_ker, ← v043024.w619487]
    calc Nat.card Φ.range ≤ Nat.card (v043024.w471688 K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (v043024.w471688 K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have w496808 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices w062250 : Φ.ker ≤ w375808 K M (T ∪ v928440 K m) (v490912 K m) ⊔ w066961 K (T ∪ v928440 K m) from
    (Nat.le_of_dvd w496808 (Subgroup.index_dvd_of_le w062250)).trans w441061
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have w275887 : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have w049568 : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) w275887)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have w577915 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) w275887) := by
    rw [w049568, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have w394419 := congrArg Units.val w577915
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, v043024.w827259] at w394419
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := w394419
  obtain ⟨w412579, a₁, b₁, ha₁, hb₁, w817069, w459112, w618152⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, w969555, w093364⟩ := hM B hB
  have w076243 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have w595136 : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have w479665 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := w479665 a₁ b₁ A w412579 w459112
  have hN2 := w479665 a₂ b₂ B JB w969555
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := w680735 (T ∪ v928440 K m) _ hx'
  have w336925 := w680735 (T ∪ v928440 K m) _ hy'
  obtain ⟨Rx, w593010⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ v928440 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨w542467, w163894⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ v928440 K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← w593010] at hxs
  rw [← w163894] at w336925
  have w753783 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ v928440 K m :=
    fun q hq h => w170270 _ _ q hq (w593010 ▸ h)
  have w033308 : ∀ q : Ideal (𝓞 K), q.IsPrime → w542467 ≤ q → q ∈ T ∪ v928440 K m :=
    fun q hq h => w170270 _ _ q hq (w163894 ▸ h)
  have w532645 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (w542467 * Ideal.relNorm (𝓞 K) w412579) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ w532645
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, w336925]
    exact w654001 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have w500163 : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have w413635 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have w966373 : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (w966373 _ hb₁) (w966373 _ ha₂)) (mul_ne_zero (w966373 _ ha₁) (w966373 _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [w966373 _ ha₁, w966373 _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← w076243, ← w076243, ← w076243, ← w076243]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ w736621 K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) w413635 * (Units.mk0 (α : K) w500163)⁻¹ * n⁻¹
  have w187101 : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [w187101]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [w375808, Subgroup.mem_inf]
    constructor
    · rw [w825554]
      intro v w573381
      have h1 := hα.2.2 v w573381
      have h2 := hβ.2.2 v w573381
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := w930162 v w573381 _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := w186004 K p (v490912 K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases w527694 : p ∈ v928440 K m
      · refine le_sup_left (b := w736621 K M) ?_
        have w179330 : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp w527694
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p w179330
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors w179330)
        have w062960 := w720619 m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [w306059 p (v490912 K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply w062960
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h w527694
        have w098827 : v490912 K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => w527694 (Multiset.mem_toFinset.mpr h))
        rw [w098827]
        have w271331 := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, w271331.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField w271331 (RingOfIntegers.not_isField K)⟩
        refine (w093867 (M := M) v _).mpr ?_
        have w217862 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) w413635 * (Units.mk0 (α : K) w500163)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr w500163
        have w168988 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr w413635
        rw [w217862, FractionalIdeal.count_mul K v w168988 (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have w970366 : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have w536415 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((w575179 (T ∪ v928440 K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (w388803 m hm _ hS _ hx').1
        have w924030 : ((w575179 (T ∪ v928440 K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (w388803 m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα w970366) hcx,
          FractionalIdeal.count_mul K v hsα w970366,
          FractionalIdeal.count_mul K v (mul_ne_zero w168988 w536415) w924030,
          FractionalIdeal.count_mul K v w168988 w536415] at hc
        have w579418 : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((w575179 (T ∪ v928440 K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply w829590
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [w579418, w579418] at hc
        have w143579 := w833856 (M := M) v A hA
        have w600512 := w833856 (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub w143579 w600512
  · rw [w066961, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨w765190, w569101⟩
    refine w246047 q w765190.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (w595136 _ ha₁)) (w595136 _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero w275887 w413635)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (w765190.isPrime.mul_le).mp h with h | h
      · exact w569101 (w033308 q w765190.isPrime h)
      · obtain ⟨Q, hQ, w417636, hQq⟩ := w925137 w412579 w817069 q w765190.isPrime h
        exact w569101 (Finset.mem_union_left _ (hQq ▸ w618152 Q hQ w417636))
    · intro h
      rcases (w765190.isPrime.mul_le).mp h with h | h
      · exact w569101 (w753783 q w765190.isPrime h)
      · obtain ⟨Q, hQ, w417636, hQq⟩ := w925137 JB hJB q w765190.isPrime h
        exact w569101 (Finset.mem_union_left _ (hQq ▸ w093364 Q hQ w417636))

end w836705

end w507089

end v648205
