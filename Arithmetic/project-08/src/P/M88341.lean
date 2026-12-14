module
public import P.M09879

@[expose] public section

namespace w387988

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma w644863 {L : Type} [Field L] [CharZero L] (w274141 : w886249)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    w685134 A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      w117578 A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold w685134
  rw [Finset.sum_congr rfl (fun k _ => w274141 L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, w047285, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma w913827 {L : Type} [Field L] [CharZero L]
    (w687484 : w384828) (w291196 : w733430) (w274141 : w886249)
    (w922893 : w685697) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (w719393 : w772445 A B p xs)
    (w905552 : ∃ h : RatFunc L, (RatFunc.C α' * w685134 A B p xs + RatFunc.C β') /
        (2 * (w685134 A B p xs ^ 3 + RatFunc.C (w566442 A p xs) * w685134 A B p xs +
          RatFunc.C (w158316 A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * w767112 A B) + w117578 A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (w870431 : 4 * w566442 A p xs ^ 3 + 27 * w158316 A B p xs ^ 2 ≠ 0)
    (w713276 : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * w566442 A p xs * β' - 3 * w158316 A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * w566442 A p xs ^ 3 + 27 * w158316 A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := w905552
  have w570370 := w719393
  unfold w772445 at w570370
  set I := w685134 A B p xs with w414730
  set A' := w566442 A p xs with hA'
  set B' := w158316 A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with w281082
  have w029106 := w690022 A B
  obtain ⟨a, b, U, hU, hb⟩ := w291196 L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := w291196 L A' B' α' β' w870431
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * w767112 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        w117578 A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * w719564 RatFunc.X) := by
    have hI := w922893 L A B A B RatFunc.X U (by rw [w796087]; simp [w767112])
      (by rw [w796087]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := w029106
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold w767112
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = w117578 A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * w719564 RatFunc.X) -
          h) := by
      rw [w395923, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * w719564 RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * w719564 RatFunc.X) by
            simp, w696854]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, w055743⟩ := w687484 L A B a b _ hΔ key
    apply w713276
    rw [w055743] at hb
    linear_combination -hb / 3
  · have w513829 : w719564 I ≠ 0 := by
      intro h0
      apply hG
      rw [← w570370, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        w117578 A B (Polynomial.aeval I U' / G * w719564 I) := by
      rw [w922893 L A B A' B' I U' w570370 w513829]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← w281082] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := w644863 w274141 A B p hp xs
    rw [← w414730] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set w352017 := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * w719564 RatFunc.X
    set w926680 := Polynomial.aeval I U' / G * w719564 I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        w117578 A B (w352017 + h - RatFunc.C b' * H - w926680) := by
      rw [w395923, w395923, w075039, w696854]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, w917417⟩ := w687484 L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * w917417

private lemma w987754 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (w566442 A p x) = w566442 (φ A) p (fun k => φ (x k)) := by
  simp [w566442, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma w202165 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (w158316 A B p x) = w158316 (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [w158316, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma w372824 {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : w566442 A p x = w566442 A p y := by
  unfold w566442
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma w838330 {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : w158316 A B p x = w158316 A B p y := by
  unfold w158316
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma w929727 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : w685134 A B p x = w685134 A B p y := by
  unfold w685134
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma w647745 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    w772445 A B p x ↔ w772445 A B p y := by
  unfold w772445
  rw [w929727 A B p h, w372824 A p h, w838330 A B p h]

private lemma w305087 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma w384340 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma w429252 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma w996239 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (w955988 W p T).a₄ = w566442 W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [w955988, w605643, w566442, e, ← Finset.mul_sum]
  ring

private lemma w579469 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (w955988 W p T).a₆ = w158316 W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆ =
      2 * (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := fun k => by
    simp only [b₂, b₄, b₆, h1, h2, h3]
    ring
  have hb : W.b₂ = 0 := by simp only [b₂, h1, h2]; ring
  have hs : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆) =
      2 * ∑ k ∈ Finset.Ico 1 p,
        (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e k)
  simp only [w955988, w413811, w158316]
  rw [hs, hb]
  ring

private lemma w468031 {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma w644498 {K : Type} [Field K] [CharZero K]
    (w659975 : w994546) (w805796 : w192437) (w979787 : w207111)
    (w687484 : w384828) (w291196 : w733430) (w274141 : w886249)
    (w922893 : w685697) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (w729210 : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (w713276 : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * w566442 A p x * PowerSeries.derivative (R := K) (w158316 A B p x) -
        3 * w158316 A B p x * PowerSeries.derivative (R := K) (w566442 A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * w566442 A p x ^ 3 + 27 * w158316 A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have w306891 : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have w183632 : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have w582633 : W.Δ ≠ 0 := by
    rw [w429252 W h1 h2 h3, hA, hB]
    have := w183632 _ (mul_ne_zero w306891 hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := w805796 _ W p T h1 h2 h3 w582633 hp w729210 hT
  rw [hA, hB, w647745 _ _ p hx] at hN
  have w905552 := w979787 K A B p x hN
  rw [w987754, w202165] at w905552
  have w701094 : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := w183632 _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have w870431 : 4 * w566442 (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * w158316 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := w659975 _ W p T w582633 hp w729210 hT
    have w863564 : (w955988 W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p w582633 hq.symm
    have w094685 : (w955988 W p T).a₁ = 0 := h1
    have w423175 : (w955988 W p T).a₂ = 0 := h2
    have hq3 : (w955988 W p T).a₃ = 0 := h3
    rw [w429252 _ w094685 w423175 hq3, w996239 W p T h1 h2 h3,
      w579469 W p T h1 h2 h3, hA, hB, w372824 _ p hx,
      w838330 _ _ p hx] at w863564
    intro h0
    apply w863564
    rw [h0, mul_zero]
  have w441598 : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := w183632 _ w713276
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := w913827 w687484 w291196 w274141 w922893 (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN w905552 w701094 w870431 w441598
  rw [← w987754, ← w202165] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem w290952 : w795076 := by
  intro w733223 w489801 w659975 w805796 w979787 w687484 w291196 w274141 w922893 K _ _ p j₀ a b l θ T x₁ w777010 hp w729210 w691869 hT hx₁ w250994
    w836948 w264725
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using w264725
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, w418967⟩ := w733223 K j₀ p T x₁ hp w729210 hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := w418967 k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have w126065 : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases w691869.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : w777010 = x (l % p) := by
    apply hinj
    rw [← w250994, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨w126065, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = w551388 j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨w126065, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact w836948
  obtain ⟨θ', w869464⟩ := w489801 K p j₀ a b l θ T₀ hp w729210 w691869 hT₀ hl
  rcases w691869.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have w345047 : θ' ^ 2 + 1 = 0 ∧ (w955988 (w362772 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (w955988 (w362772 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases w869464 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨w425588, w148024, w833170⟩ := w345047
    have h1 : (w529820 K 1728).a₁ = 0 := by simp [w529820, w362772]
    have h2 : (w529820 K 1728).a₂ = 0 := by simp [w529820, w362772]
    have h3 : (w529820 K 1728).a₃ = 0 := by simp [w529820, w362772]
    have hA : (w529820 K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [w529820, w362772]
    have hB : (w529820 K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [w529820, w362772]
    have w143579 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have w600512 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have w777573 : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have w932080 : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [w143579, w600512]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have w648101 := w644498 w659975 w805796 w979787 w687484 w291196 w274141 w922893 (w529820 K 1728)
      _ _ p T x h1 h2 h3 hA hB hp w729210 hT hx' w777573 w932080
    rw [w143579, w600512] at w648101
    have w774279 := congrArg (PowerSeries.constantCoeff (R := K)) w648101
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      w468031, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at w774279
    set w560602 := PowerSeries.constantCoeff (R := K) (w566442 (PowerSeries.C (-27 : K)) p x) with w451428
    set w355749 := PowerSeries.constantCoeff (R := K)
      (w158316 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with w244802
    have w087246 : (w955988 (w362772 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [w955988, w362772]
    have w105579 : (w955988 (w362772 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [w955988, w362772]
    have w358612 : (w955988 (w362772 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [w955988, w362772]
    have w507342 : w560602 = (w955988 (w362772 1728 (0 : K)) p T₀).a₄ := by
      rw [w451428, w987754 (PowerSeries.constantCoeff (R := K)), w372824 _ p hc,
        w996239 _ p T₀ (by simp [w362772]) (by simp [w362772])
          (by simp [w362772])]
      simp [w362772]
    have w966329 : w355749 = (w955988 (w362772 1728 (0 : K)) p T₀).a₆ := by
      rw [w244802, w202165 (PowerSeries.constantCoeff (R := K)), w838330 _ _ p hc,
        w579469 _ p T₀ (by simp [w362772]) (by simp [w362772])
          (by simp [w362772])]
      simp [w362772]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * w425588
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * w560602 = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [w507342, ← w305087 _ w087246 w105579 w358612]
      exact w148024
    have w541189 : w560602 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have w535042 : w355749 = 0 := by
      have e : -864 * w355749 = 0 := by rw [w966329, ← w384340 _ w087246 w105579 w358612]; exact w833170
      linear_combination -e / 864
    rw [w535042] at w774279
    refine ⟨PowerSeries.C (-48 : K) * w566442 (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        w158316 (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [w305087 (w955988 _ p T) h1 h2 h3, w996239 _ p T h1 h2 h3, hA,
        w372824 _ p hx',
        ← w987754, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [w384340 (w955988 _ p T) h1 h2 h3, w579469 _ p T h1 h2 h3, hA, hB,
        w838330 _ _ p hx', ← w202165, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← w451428]
      apply mul_left_cancel₀ w541189
      linear_combination 9216 * w774279
  · subst hj
    have w345047 : θ' ^ 2 + θ' + 1 = 0 ∧ (w955988 (w362772 0 (0 : K)) p T₀).c₄ = 0 ∧
        (w955988 (w362772 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases w869464 with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨w425588, w148024, w833170⟩ := w345047
    have h1 : (w529820 K 0).a₁ = 0 := by simp [w529820, w362772]
    have h2 : (w529820 K 0).a₂ = 0 := by simp [w529820, w362772]
    have h3 : (w529820 K 0).a₃ = 0 := by simp [w529820, w362772]
    have hA : (w529820 K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [w529820, w362772]
    have hB : (w529820 K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [w529820, w362772]
    have w143579 : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have w600512 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have w777573 : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have w932080 : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [w143579, w600512]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have w648101 := w644498 w659975 w805796 w979787 w687484 w291196 w274141 w922893 (w529820 K 0)
      _ _ p T x h1 h2 h3 hA hB hp w729210 hT hx' w777573 w932080
    rw [w143579, w600512] at w648101
    have w774279 := congrArg (PowerSeries.constantCoeff (R := K)) w648101
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      w468031, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at w774279
    set w560602 := PowerSeries.constantCoeff (R := K)
      (w566442 (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with w451428
    set w355749 := PowerSeries.constantCoeff (R := K)
      (w158316 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with w244802
    have w087246 : (w955988 (w362772 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [w955988, w362772]
    have w105579 : (w955988 (w362772 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [w955988, w362772]
    have w358612 : (w955988 (w362772 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [w955988, w362772]
    have w507342 : w560602 = (w955988 (w362772 0 (0 : K)) p T₀).a₄ := by
      rw [w451428, w987754 (PowerSeries.constantCoeff (R := K)), w372824 _ p hc,
        w996239 _ p T₀ (by simp [w362772]) (by simp [w362772])
          (by simp [w362772])]
      simp [w362772]
    have w966329 : w355749 = (w955988 (w362772 0 (0 : K)) p T₀).a₆ := by
      rw [w244802, w202165 (PowerSeries.constantCoeff (R := K)), w838330 _ _ p hc,
        w579469 _ p T₀ (by simp [w362772]) (by simp [w362772])
          (by simp [w362772])]
      simp [w362772]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * w425588
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have w535042 : -864 * w355749 = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [w966329, ← w384340 _ w087246 w105579 w358612]
      exact w833170
    have w408673 : w355749 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at w535042
      exact pow_ne_zero 6 hκ (by linear_combination -w535042 / 46656)
    have ha4 : w560602 = 0 := by
      have e : -48 * w560602 = 0 := by rw [w507342, ← w305087 _ w087246 w105579 w358612]; exact w148024
      linear_combination -e / 48
    rw [ha4] at w774279
    refine ⟨PowerSeries.C (-48 : K) * w566442 (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        w158316 (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [w305087 (w955988 _ p T) h1 h2 h3, w996239 _ p T h1 h2 h3, hA,
        w372824 _ p hx', ← w987754, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [w384340 (w955988 _ p T) h1 h2 h3, w579469 _ p T h1 h2 h3, hA, hB,
        w838330 _ _ p hx', ← w202165, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← w244802]
      apply mul_left_cancel₀ w408673
      linear_combination (256 / 27) * w774279


end w387988
