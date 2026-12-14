import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem w722206 (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem v705030 {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem w123586 (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← w722206]
  exact v705030 (X_sub_C_ne_zero a)

private theorem w044390 (hM : w458836) (hA : w290944) (hC : w620385) {F : Type} [Field F]
    [Algebra k F] [w030724 k F] (P : w877358 k F) {c : k} (hc : c ≠ 0) {v : F} (w573381 : P.v494659 1 v) :
    P.v121985 (algebraMap k F c + v) = 0 := by
  have h0 : P.v494659 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.w133803 hC c) (P.w826404 (by norm_num) w573381)
  have w713276 : algebraMap k F c + v ≠ 0 := by
    intro h
    have w144612 : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.w493646 hC
    rw [w144612]
    exact P.w621548 hM w573381
  rcases h0 with h | h
  · exact absurd h w713276
  by_contra h1
  have w112245 : P.v494659 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.w305260 hM hA w112245 w573381
  rw [add_sub_cancel_right] at hsub
  exact hc (P.w493646 hC hsub)

private theorem w237611 (hD : w480225) {F : Type} [Field F] [Algebra k F] [w030724 k F]
    (P : w877358 k F) : ∃ z : F, P.v121985 z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold w877358.v121985
  simp only [hmem, ↓reduceIte]
  unfold w877358.w600707
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have w313712 : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero w313712))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [w030724 k (RatFunc k)]

private theorem w916043 (hM : w458836) (P : w877358 k (RatFunc k)) (s : Multiset k) :
    P.v121985 (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.v976526 hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (v705030 (X_sub_C_ne_zero a)) (v705030 hs),
      w722206, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem w411242 (hM : w458836) (P : w877358 k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.v121985 f = P.v121985 (algebraMap k[X] (RatFunc k) f.num) -
      P.v121985 (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.w620740 hM (v705030 (RatFunc.num_ne_zero hf))
    (v705030 (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem w266897 (hM : w458836) (hC : w620385) (P : w877358 k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.v121985 (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (v705030 (C_ne_zero.mpr hl)) (v705030 hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    w916043 hM P]

private theorem w544522 (hM : w458836) (hC : w620385) (P : w877358 k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.v121985 f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [w411242 hM P hf, w266897 hM hC P (RatFunc.num_ne_zero hf),
    w266897 hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem w067085 (hM : w458836) (hC : w620385) (hR : w420554)
    (P Q : w877358 k (RatFunc k))
    (h : ∀ a : k, P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.v121985 (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have w472461 : ∀ f : RatFunc k, f ≠ 0 → P.v121985 f = Q.v121985 f := by
    intro f hf
    rw [w411242 hM P hf, w411242 hM Q hf,
      w266897 hM hC P (RatFunc.num_ne_zero hf),
      w266897 hM hC P (RatFunc.denom_ne_zero f),
      w266897 hM hC Q (RatFunc.num_ne_zero hf),
      w266897 hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply w877358.w906786
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.w428718 hf, Q.w428718 hf, w472461 f hf]

private theorem w552263 (hD : w480225) (hM : w458836) (hA : w290944) (hC : w620385)
    (hR : w420554) (P : w877358 k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := w237611 hD P
  have w333658 : z ≠ 0 := by
    rintro rfl
    rw [P.v511322] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.v494659 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.w305260 hM hA hX (P.w133803 hC b) with h | h
      · exact absurd h (w123586 b)
      · exact h
    have hex : ∃ a : k, P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra w264725
      push Not at w264725
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := w544522 hM hC P 0 (fun a => by rw [w264725 a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have w258893 : ∀ b : k, b ≠ a → P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact w044390 hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.v121985 z := by
      refine w544522 hM hC P _ (fun b => ?_) w333658
      by_cases hb : b = a
      · rw [hb]
      · rw [w258893 b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact w258893 b hb
  · right
    have w966046 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.v121985 (RatFunc.X : RatFunc k) < 0 := by
      rw [P.w428718 w966046] at hX
      omega
    have w264725 : ∀ b : k, P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.v121985 (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.v494659 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.v494659 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.w926864 hM w966046]; omega)
        simpa using P.w058150 hM (P.w133803 hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have w713276 : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact w123586 b heq
      rw [heq, hM k _ P _ _ w966046 w713276, w044390 hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.v121985 (RatFunc.X : RatFunc k) ∣ P.v121985 z :=
      w544522 hM hC P _ (fun b => by rw [w264725 b]) w333658
    rw [hz] at hdvd
    have hle : -P.v121985 (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [w264725 b]
    omega

end Rat

private noncomputable def w945571 (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem w921989 (a c : k) :
    (w945571 a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem w925937 (a : k) :
    (w945571 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← w722206, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem w243278 (a : k) :
    ¬ (w945571 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (w123586 a)), inv_inv]
  exact w925937 a

private noncomputable def w906604 (a : k) : w877358 k (RatFunc k) where
  R := ((w945571 a).valuation (RatFunc k)).valuationSubring
  w329091 c := w921989 a c
  ne_top h := w243278 a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((w945571 a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def w630121 : w877358 k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  w329091 c := by
    show RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C k hc]
  ne_top h := by
    have hm : (RatFunc.X : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega

section w706234

variable [w030724 k (RatFunc k)] [IsAlgClosed k]

private theorem w450651 (hD : w480225) (hM : w458836) (hA : w290944) (hC : w620385)
    (hR : w420554) (P : w877358 k (RatFunc k)) {a : k}
    (ha : P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases w552263 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have w824370 : a = a' := by
      by_contra w713276
      rw [h a] at ha
      simp [w713276] at ha
    subst w824370
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem w331354 (hD : w480225) (hM : w458836) (hA : w290944) (hC : w620385)
    (hR : w420554) (P : w877358 k (RatFunc k)) (hX : P.v121985 (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.v121985 (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases w552263 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem w819752 (hD : w480225) (hM : w458836) (hA : w290944) (hC : w620385)
    (hR : w420554) (a : k) :
    (w906604 a).v121985 (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (w906604 a).v494659 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (w906604 a) _).mp (w925937 a).le
  have hinv : ¬ (w906604 a).v494659 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    w243278 a ((hR k _ (w906604 a) _).mpr h)
  have w713276 := w123586 a
  rw [(w906604 a).w428718 w713276] at hmem
  rw [(w906604 a).w428718 (inv_ne_zero w713276), (w906604 a).w926864 hM w713276] at hinv
  rcases w552263 hD hM hA hC hR (w906604 a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem w264813 (hD : w480225) (hM : w458836) (hA : w290944) (hC : w620385)
    (hR : w420554) : (w630121 (k := k)).v121985 RatFunc.X = -1 := by
  have hX : ¬ (w630121 (k := k)).v494659 0 RatFunc.X := fun h => by
    have hm := (hR k _ w630121 _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases w552263 hD hM hA hC hR (w630121 (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end w706234

theorem w831262 : w521499 := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases w552263 hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨w906604 a, w819752 hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply w067085 hM hC hR
    intro b
    rw [w450651 hD hM hA hC hR Q hQ b,
      w450651 hD hM hA hC hR (w906604 a) (w819752 hD hM hA hC hR a) b]
  · refine ⟨w630121, w264813 hD hM hA hC hR, fun Q hQ => ?_⟩
    apply w067085 hM hC hR
    intro b
    rw [w331354 hD hM hA hC hR Q hQ b,
      w331354 hD hM hA hC hR w630121 (w264813 hD hM hA hC hR) b]

end w439130.w902588
