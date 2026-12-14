module
public import P.M35595

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial

section w278321

private theorem w667459 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (w190203 : q ≠ 0) (w094685 : q < 1) {a b : ℤ} (h : a ≤ b) : q ^ b ≤ q ^ a := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  rw [zpow_add₀ w190203, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' w094685.le n)

private theorem w047746 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (w190203 : q ≠ 0) (w094685 : q < 1) {a b : ℤ} (h : a < b) : q ^ b < q ^ a := by
  calc q ^ b ≤ q ^ (a + 1) := w667459 w190203 w094685 (Int.add_one_le_iff.2 h)
    _ = q * q ^ a := by rw [zpow_add_one₀ w190203, mul_comm]
    _ < 1 * q ^ a := mul_lt_mul_of_pos_right w094685 (zero_lt_iff.2 (zpow_ne_zero a w190203))
    _ = q ^ a := one_mul _

private theorem w145448 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (w190203 : q ≠ 0) (w094685 : q < 1) {a b : ℤ} (h : q ^ b ≤ q ^ a) : a ≤ b :=
  not_lt.1 fun hba => (w047746 w190203 w094685 hba).not_ge h

private theorem w296755 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (w190203 : q ≠ 0) (w094685 : q < 1) {a b : ℤ} (h : q ^ b < q ^ a) : a < b :=
  not_le.1 fun hba => (w667459 w190203 w094685 hba).not_gt h

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem w492563 (t x : K) :
    (∀ O : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O) ↔
      IsIntegral (Algebra.adjoin F {t}) x := by
  have key : x ∈ (integralClosure (Subring.closure (Set.range (algebraMap F K) ∪ {t})) K).toSubring
      ↔ IsIntegral (Algebra.adjoin F {t}) x := by
    rw [← Algebra.adjoin_eq_ring_closure, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact Iff.rfl
  rw [← key, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  constructor
  · intro h V
    have hV := V.2
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff] at hV
    exact h V.1 hV.1 hV.2
  · intro h O hc ht
    refine h ⟨O, ?_⟩
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
    exact ⟨hc, ht⟩

private theorem w713358 {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K}
    (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hc _) (pow_mem ht _)

private theorem w468202 {P : F[X][X]} {t y : K} (hP : P.Monic)
    (hy : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0) {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) : y ∈ O := by
  refine (w492563 (F := F) t y).2 ?_ O hc ht
  let φ : F[X] →+* Algebra.adjoin F {t} :=
    (aeval (⟨t, Algebra.self_mem_adjoin_singleton F t⟩ : Algebra.adjoin F {t})).toRingHom
  have hφ : (algebraMap (Algebra.adjoin F {t}) K).comp φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext <;> intros <;> simp [φ]
  refine ⟨P.map φ, hP.map φ, ?_⟩
  rw [eval₂_map, hφ, hy]

private theorem eval₂_mem {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) {t y : K}
    (ht : t ∈ O) (hy : y ∈ O) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (w713358 hc ht (A.coeff i)) (pow_mem hy _)

private theorem w691423 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {p s : F[X]}
    (hps : IsCoprime p s) (hp : O.valuation (aeval t p) < 1) :
    O.valuation (aeval t s) = 1 := by
  obtain ⟨u, w, huw⟩ := hps
  have hle : ∀ q : F[X], O.valuation (aeval t q) ≤ 1 := fun q =>
    (O.valuation_le_one_iff _).2 (w713358 hc ht q)
  refine le_antisymm (hle s) (not_lt.1 fun hs => ?_)
  have h1 : O.valuation (aeval t (u * p + w * s)) < 1 := by
    rw [map_add, map_mul, map_mul]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hle u)).trans_lt hp
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hle w)).trans_lt hs
  rw [huw, map_one, map_one] at h1
  exact lt_irrefl _ h1

private theorem w611460 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) (r : F[X]) :
    r ≠ 0 → O.valuation (aeval t r) < 1 →
      ∃ p : F[X], Irreducible p ∧ p ∣ r ∧ O.valuation (aeval t p) < 1 := by
  refine UniqueFactorizationMonoid.induction_on_prime r ?_ ?_ ?_
  · intro h; exact absurd rfl h
  · intro x hx _ hlt
    exact absurd (w691423 hc ht (isCoprime_self.2 hx) hlt) hlt.ne
  · intro a p ha hp ih _ hlt
    rw [map_mul, map_mul] at hlt
    by_cases w618899 : O.valuation (aeval t p) < 1
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, w618899⟩
    · have hp1 : O.valuation (aeval t p) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (w713358 hc ht p)) (not_lt.1 w618899)
      rw [hp1, one_mul] at hlt
      obtain ⟨q, hq, hqa, w329053⟩ := ih ha hlt
      exact ⟨q, hq, hqa.mul_left p, w329053⟩

private theorem w491729 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) {Δ : F[X]} (hΔ : Δ ≠ 0) :
    ∃ a : ℕ, a ≤ Δ.natDegree ∧ O.valuation (aeval t Δ) = O.valuation (aeval t r) ^ a := by
  obtain ⟨p, hp, hpr, w618899⟩ := w611460 hc ht r hr.ne_zero hlt
  obtain ⟨s', rfl⟩ := hpr
  have w422160 : ¬ p ∣ s' := fun h => hp.not_isUnit (hr p (mul_dvd_mul_left p h))
  have hrv : O.valuation (aeval t (p * s')) = O.valuation (aeval t p) := by
    rw [map_mul, map_mul,
      w691423 hc ht ((hp.coprime_iff_not_dvd).2 w422160) w618899, mul_one]
  obtain ⟨a, s, hps, rfl⟩ := WfDvdMonoid.max_power_factor hΔ hp
  refine ⟨a, ?_, ?_⟩
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hΔ
    rw [natDegree_mul (pow_ne_zero _ hp.ne_zero) hs0, natDegree_pow]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hp)
    nlinarith
  · rw [hrv, map_mul, map_mul,
      w691423 hc ht ((hp.coprime_iff_not_dvd).2 hps) w618899, mul_one,
      map_pow, map_pow]

variable {D : Derivation F K K} {t : K} {r : F[X]}

private theorem w274085 {S : Set K} {i : ℕ}
    (hS : ∀ (e' : ℕ) (g : K), g ∈ S → w296466 D t r e' i g ∈ S) :
    ∀ (n : ℕ) (g : K), g ∈ S → w747323 D t r i n g ∈ S
  | 0, _, hg => hg
  | n + 1, g, hg => hS (n + 1) _ (w274085 hS n g hg)

private theorem w994647 {S : Set K} {n : ℕ}
    (hS : ∀ (e' i : ℕ) (g : K), g ∈ S → w296466 D t r e' i g ∈ S) :
    ∀ (M : ℕ) (g : K), g ∈ S → w950323 D t r n M g ∈ S
  | 0, _, hg => hg
  | M + 1, g, hg =>
    w994647 hS M _ (w274085 (fun e' g hg => hS e' (M + 1) g hg) n g hg)

private theorem w843603 {O : ValuationSubring K} {π : K} (w452736 : π ≠ 0)
    (w237831 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) {x : K} {j : ℤ}
    (hx : O.valuation x < O.valuation π ^ j) : O.valuation x ≤ O.valuation π ^ (j + 1) := by
  have w190203 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := hdisc x hx0
  rw [hm] at hx ⊢
  exact w667459 w190203 w237831 (Int.add_one_le_iff.2 (w296755 w190203 w237831 hx))

private theorem w226092 [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e : ℕ} {π : K} (he0 : 0 < e)
    (w452736 : π ≠ 0) (w237831 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f)
    (e' i : ℕ) (j : ℤ) (g : K) (hg : O.valuation g ≤ O.valuation π ^ j) :
    O.valuation (w296466 D t r e' i g) ≤ O.valuation π ^ j ∧
      (e' = e → (i : ℤ) = -j →
        O.valuation (w296466 D t r e' i g) ≤ O.valuation π ^ (j + 1)) := by
  have w190203 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
  by_cases hg0 : g = 0
  · have h0 : w296466 D t r e' i g = 0 := by simp [w296466, hg0]
    rw [h0, map_zero]
    exact ⟨zero_le, fun _ _ => zero_le⟩
  obtain ⟨m, hm⟩ := hdisc g hg0
  have hjm : j ≤ m := w145448 w190203 w237831 (by rw [← hm]; exact hg)
  have hlt := hlead g m hg0 hm
  set h := aeval t r * D g - (m : K) / e * (aeval t (derivative r) * g) with hh
  set c : K := (e' : K) * ((m : K) / e) + i with hc'
  have hsplit : w296466 D t r e' i g = (e' : K) * h + c * (aeval t (derivative r) * g) := by
    simp only [w296466, hh, hc']; ring
  have w515693 : O.valuation c ≤ 1 := by
    rw [O.valuation_le_one_iff]
    have : c = algebraMap F K ((e' : F) * ((m : F) / e) + i) := by simp [hc']
    rw [this]; exact hc _
  have w232957 : O.valuation (e' : K) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O e')
  have w086762 : O.valuation (aeval t (derivative r)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (w713358 hc ht _)
  have h1 : O.valuation ((e' : K) * h) < O.valuation g := by
    rw [map_mul]; exact (mul_le_of_le_one_left' w232957).trans_lt hlt
  have h2 : O.valuation (c * (aeval t (derivative r) * g)) ≤ O.valuation g := by
    rw [map_mul, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left' (mul_le_one' w515693 w086762)
  have w137697 : O.valuation (w296466 D t r e' i g) ≤ O.valuation g := by
    rw [hsplit]; exact Valuation.map_add_le _ h1.le h2
  refine ⟨w137697.trans hg, fun hee hij => w843603 w452736 w237831 hdisc ?_⟩
  rcases hjm.lt_or_eq with hjm | hjm
  · exact w137697.trans_lt (hm ▸ w047746 w190203 w237831 hjm)
  · have he : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0.ne'
    have w838541 : ((i : ℤ) : K) = ((-m : ℤ) : K) := by rw [hij, hjm]
    push_cast at w838541
    have hc0 : c = 0 := by rw [hc', hee, w838541]; field_simp; ring
    rw [hsplit, hc0, zero_mul, add_zero]
    exact h1.trans_le hg

private theorem w889909 [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e : ℕ} {π : K} (he0 : 0 < e)
    (w452736 : π ≠ 0) (w237831 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f) (i : ℕ) :
    ∀ n : ℕ, e ≤ n → ∀ g : K, O.valuation g ≤ O.valuation π ^ (-(i : ℤ)) →
      O.valuation (w747323 D t r i n g) ≤ O.valuation π ^ (-(i : ℤ) + 1)
  | 0, hn, _, _ => absurd he0 (by omega)
  | n + 1, hn, g, hg => by
    have hfac := w226092 (D := D) hc ht he0 w452736 w237831 hdisc hlead (n + 1) i
    rcases Nat.lt_or_ge n e with w713276 | w713276
    · have heq : n + 1 = e := by omega
      have w660186 : w747323 D t r i n g ∈ {x : K | O.valuation x ≤ O.valuation π ^ (-(i : ℤ))} :=
        w274085 (fun e' x         hx => (w226092 (D := D) hc ht he0 w452736 w237831 hdisc hlead
          e' i _ x hx).1) n g hg
      exact (hfac _ _ w660186).2 heq (by ring)
    · exact (hfac _ _ (w889909 hc ht he0 w452736 w237831 hdisc hlead i n w713276 g hg)).1

private theorem w203300 [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e n : ℕ} {π : K} (he0 : 0 < e)
    (w841737 : e ≤ n) (w452736 : π ≠ 0) (w237831 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f) :
    ∀ (M : ℕ) (g : K), O.valuation g ≤ O.valuation π ^ (-(M : ℤ)) →
      O.valuation (w950323 D t r n M g) ≤ 1
  | 0, g, hg => by
    change O.valuation g ≤ 1
    simpa using hg
  | M + 1, g, hg => by
    refine w203300 hc ht he0 w841737 w452736 w237831 hdisc hlead M _ ?_
    have h := w889909 hc ht he0 w452736 w237831 hdisc hlead (M + 1) n w841737 g hg
    have hM : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by push_cast; ring
    rw [hM] at h
    exact h

theorem w378902 : w188781 := by
  intro w947525 F K _ _ _ _ P t y r D k M hK w245098 w295639 w378312 hr hdvd hM f A hf
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  refine (w492563 (F := F) t _).1 ?_
  intro O hc ht
  obtain ⟨hunit, w092302⟩ := w947525 F K P t y r D k O hK w245098 w295639 w378312 hr hdvd hc ht
  have w287946 := eval₂_mem hc ht (w468202 w295639 w245098.root hc ht) A
  have hle : ∀ q : F[X], O.valuation (aeval t q) ≤ 1 := fun q =>
    (O.valuation_le_one_iff _).2 (w713358 hc ht q)
  have w647932 : P.discr ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hdvd
    exact pow_ne_zero k hr.ne_zero hdvd
  rcases (hle r).lt_or_eq with hlt | heq
  · obtain ⟨e, π, he0, w971338, w452736, w237831, hdisc, w795422, hlead⟩ := w092302 hlt
    obtain ⟨a, w738227, hva⟩ := w491729 hc ht hr hlt w647932
    have w190203 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
    have hN : O.valuation (aeval t P.discr) = O.valuation π ^ ((e * a : ℕ) : ℤ) := by
      rw [hva, w795422, zpow_natCast, pow_mul]
    have w728137 : O.valuation π ^ ((e * a : ℕ) : ℤ) * O.valuation f ≤ 1 := by
      rw [← hN, ← map_mul, hf]
      exact (O.valuation_le_one_iff _).2 w287946
    have hf1 : O.valuation f ≤ O.valuation π ^ (-((e * a : ℕ) : ℤ)) := by
      calc O.valuation f = O.valuation π ^ (-((e * a : ℕ) : ℤ)) *
            (O.valuation π ^ ((e * a : ℕ) : ℤ) * O.valuation f) := by
            rw [← mul_assoc, ← zpow_add₀ w190203, neg_add_cancel, zpow_zero, one_mul]
        _ ≤ O.valuation π ^ (-((e * a : ℕ) : ℤ)) * 1 := by gcongr
        _ = _ := mul_one _
    have w284325 : ((e * a : ℕ) : ℤ) ≤ M := by
      exact_mod_cast (Nat.mul_le_mul w971338 w738227).trans hM
    have hf' : O.valuation f ≤ O.valuation π ^ (-(M : ℤ)) :=
      hf1.trans (w667459 w190203 w237831 (neg_le_neg w284325))
    rw [← O.valuation_le_one_iff]
    exact w203300 hc ht he0 w971338 w452736 w237831 hdisc hlead M f hf'
  · have hD := hunit heq
    obtain ⟨w, hw⟩ := hdvd
    have h1 : O.valuation (aeval t P.discr) * O.valuation (aeval t w) = 1 := by
      rw [← map_mul, ← map_mul, ← hw, map_pow, map_pow, heq, one_pow]
    have w289730 : O.valuation (aeval t P.discr) = 1 := by
      refine le_antisymm (hle _) (not_lt.1 fun h => ?_)
      have h2 := (mul_le_of_le_one_right' (hle w)).trans_lt h
      rw [h1] at h2
      exact lt_irrefl _ h2
    have w439759 : f ∈ O := by
      rw [← O.valuation_le_one_iff]
      have h3 := (O.valuation_le_one_iff _).2 w287946
      rw [← hf, map_mul, w289730, one_mul] at h3
      exact h3
    refine w994647 (S := (O : Set K)) (fun e' i g hg => ?_) M f w439759
    exact add_mem (mul_mem (natCast_mem O e') (mul_mem (w713358 hc ht r) (hD g hg)))
      (mul_mem (natCast_mem O i) (mul_mem (w713358 hc ht _) hg))

end w278321

end w387988.w897473
