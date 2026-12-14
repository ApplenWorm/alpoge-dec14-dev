import P.M41859
import Mathlib

section

noncomputable section

namespace w403962.w290609.v555161.w546240
open w702762

open NumberField Module

theorem w657757 {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    IsLocalRing (ZMod (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
  exact IsLocalRing.of_surjective' (PadicInt.toZModPow k) (ZMod.ringHom_surjective _)

theorem w643227 {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]
    [DecidableEq ι] (E : Matrix ι ι R) (hE : E * E = E) (h0 : E ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ Fintype.card ι ∧ E.trace = r := by
  set f := Matrix.toLin' E with hf
  have w094532 : IsIdempotentElem f := by
    change f.comp f = f
    rw [hf, ← Matrix.toLin'_mul, hE]
  have w424751 : LinearMap.IsProj (LinearMap.range f) f :=
    (LinearMap.isProj_range_iff_isIdempotentElem f).2 w094532
  have hff : ∀ y, f (f y) = f y := fun y ↦ w424751.map_id _ (LinearMap.mem_range_self f y)
  let s₁ : (ι → R) →ₗ[R] LinearMap.range f := f.rangeRestrict
  have hs₁ : s₁.comp (LinearMap.range f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨y, hy⟩ ↦ Subtype.ext (w424751.map_id y hy)
  let s₂ : (ι → R) →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - f).codRestrict (LinearMap.ker f) fun y ↦ by
      simp [hff]
  have hs₂ : s₂.comp (LinearMap.ker f).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨y, hy⟩ ↦ Subtype.ext (by simp [s₂, LinearMap.mem_ker.1 hy])
  have : Module.Projective R (LinearMap.range f) :=
    Module.Projective.of_split _ _ hs₁
  have : Module.Projective R (LinearMap.ker f) :=
    Module.Projective.of_split _ _ hs₂
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective s₁ fun y ↦ ⟨_, LinearMap.congr_fun hs₁ y⟩
  have : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective s₂ fun y ↦ ⟨_, LinearMap.congr_fun hs₂ y⟩
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (LinearMap.ker f) := Module.free_of_flat_of_isLocalRing
  refine ⟨finrank R (LinearMap.range f), ?_, ?_, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, Ne, Module.finrank_eq_zero_iff_of_free,
      Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot, hf,
      LinearEquiv.map_eq_zero_iff]
    exact h0
  · calc finrank R (LinearMap.range f) ≤ finrank R (ι → R) := Submodule.finrank_le _
      _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card R
  · rw [← Matrix.trace_toLin'_eq, ← hf, w424751.trace]

theorem w924749 {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : finrank ℚ K < p ^ k) (x : 𝓞 K)
    (hx : x * x - x ∈ Ideal.span {(p : 𝓞 K) ^ k}) (hx0 : x ∉ Ideal.span {(p : 𝓞 K) ^ k}) :
    ¬ (p : ℤ) ^ k ∣ Algebra.trace ℤ (𝓞 K) x := by
  classical
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have w532320 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero] at hk
      omega
    · exact h
  have := w657757 hp w532320
  let b := RingOfIntegers.basis K
  let φ : ℤ →+* ZMod (p ^ k) := Int.castRingHom _
  have hφ : φ ((p : ℤ) ^ k) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx
  have hy' : x * x - x = ((p : ℤ) ^ k) • y := by
    rw [← hy, zsmul_eq_mul]
    push_cast
    ring
  set M := Algebra.leftMulMatrix b x with hM
  have w432643 : M * M - M = ((p : ℤ) ^ k) • Algebra.leftMulMatrix b y := by
    rw [hM, ← map_mul, ← map_sub, hy', map_zsmul]
  set E := φ.mapMatrix M with hE
  have w004449 : E * E = E := by
    rw [← sub_eq_zero, hE, ← map_mul, ← map_sub, w432643]
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hφ,
      zero_mul, Matrix.zero_apply]
  have w076856 : E ≠ 0 := by
    intro h
    apply hx0
    have hdvd : ∀ i j, (p : ℤ) ^ k ∣ M i j := by
      intro i j
      have := congrFun (congrFun h i) j
      simp only [hE, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, φ,
        Int.coe_castRingHom] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have w430188 : ∀ i, (p : ℤ) ^ k ∣ b.repr x i := by
      intro i
      have := congrFun (Algebra.leftMulMatrix_mulVec_repr b x 1) i
      rw [mul_one] at this
      rw [← this, Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hdvd i j) _
    rw [← b.sum_repr x]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [Ideal.mem_span_singleton, zsmul_eq_mul]
    refine dvd_mul_of_dvd_left ?_ _
    have := (Int.castRingHom (𝓞 K)).map_dvd (w430188 i)
    simpa using this
  obtain ⟨r, hr1, hrd, w139988⟩ := w643227 E w004449 w076856
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  intro w592256
  rw [Algebra.trace_eq_matrix_trace b x, ← hM] at w592256
  have h1 : φ M.trace = 0 := by
    obtain ⟨c, hc⟩ := w592256
    rw [hc, map_mul, hφ, zero_mul]
  have h2 : φ M.trace = E.trace := by
    simp [Matrix.trace, hE, map_sum]
  rw [h2, w139988, ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (by omega) h1
  have : r ≤ finrank ℚ K := by
    rw [← hcard]
    exact hrd
  omega

theorem w606610 {K : Type*} [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [hP : P.IsPrime]
    (N : ℕ) (hN : N ≠ 0) (w003307 : (N : 𝓞 K) ∈ P) : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (p : 𝓞 K) ∈ P := by
  induction N using Nat.recOnMul with
  | zero => exact absurd rfl hN
  | one => exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using w003307)) hP.ne_top
  | prime q hq => exact ⟨q, hq, dvd_rfl, w003307⟩
  | mul a c ha hc =>
    rw [Nat.cast_mul] at w003307
    rcases hP.mem_or_mem w003307 with h | h
    · obtain ⟨q, hq, hqa, w681560⟩ := ha (left_ne_zero_of_mul hN) h
      exact ⟨q, hq, dvd_mul_of_dvd_left hqa c, w681560⟩
    · obtain ⟨q, hq, hqc, w681560⟩ := hc (right_ne_zero_of_mul hN) h
      exact ⟨q, hq, dvd_mul_of_dvd_right hqc a, w681560⟩

theorem w464306 {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 K)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) (hpP : (p : 𝓞 K) ∈ P)
    (n : ℕ) (hn : P ^ n ∣ differentIdeal ℤ (𝓞 K)) :
    P ^ n ∣ Ideal.span {(p : 𝓞 K) ^ finrank ℚ K} := by
  classical
  set d := finrank ℚ K with w760176
  set J := Ideal.span {(p : 𝓞 K) ^ d} with w087727
  have hd : 0 < d := Module.finrank_pos
  have w632629 : J ≠ ⊥ := by
    rw [w087727, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hex : ∃ a, ¬ P ^ (a + 1) ∣ J := by
    by_contra h
    push Not at h
    have w595136 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have hP1 : 1 < Ideal.absNorm P := by
      have h0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have h1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
      omega
    have hdvd := map_dvd Ideal.absNorm (h (Ideal.absNorm J))
    rw [map_pow] at hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero w595136) hdvd
    have hlt : Ideal.absNorm J < Ideal.absNorm P ^ (Ideal.absNorm J + 1) :=
      (Nat.lt_pow_self hP1).trans (Nat.pow_lt_pow_right hP1 (Nat.lt_succ_self _))
    omega
  set a := Nat.find hex with w112074
  have ha : ¬ P ^ (a + 1) ∣ J := Nat.find_spec hex
  have hPJ : P ∣ J := by
    rw [Ideal.dvd_iff_le, w087727, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_of_mem P hpP d hd
  have w350689 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (by rw [h, zero_add, pow_one]; exact hPJ) ha
    · exact h
  have haJ : P ^ a ∣ J := by
    have h := Nat.find_min hex (Nat.sub_one_lt w350689.ne')
    rw [← w112074, Nat.sub_add_cancel w350689] at h
    exact not_not.1 h
  obtain ⟨Q, hQ⟩ := haJ
  have hQP : ¬ Q ≤ P := by
    intro h
    apply ha
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 h)
  have hmax : P.IsMaximal := hP.isMaximal hP0
  have hsup : P ^ a ⊔ Q = ⊤ := by
    have h1 : P ⊔ Q = ⊤ := by
      by_contra h
      exact hQP (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
    exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 h1).pow_left (m := a))
  obtain ⟨u, hu, x, hxQ, w960908⟩ := Submodule.mem_sup.1
      (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ P ^ a ⊔ Q)
  have hx1 : x - 1 ∈ P ^ a := by
    have : x - 1 = -u := by rw [← w960908]; ring
    rw [this]
    exact neg_mem hu
  have hxx : x * x - x ∈ J := by
    have : x * x - x = (x - 1) * x := by ring
    rw [this, hQ]
    exact Ideal.mul_mem_mul hx1 hxQ
  have hx0 : x ∉ J := by
    intro hxJ
    have h1 : x - 1 ∈ P := Ideal.pow_le_self w350689.ne' hx1
    have h2 : x ∈ P := Ideal.dvd_iff_le.1 hPJ hxJ
    have : (1 : 𝓞 K) ∈ P := by simpa using sub_mem h2 h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
  have hdk : finrank ℚ K < p ^ d := Nat.lt_pow_self hp.one_lt
  have w592256 := w924749 hp hdk x hxx hx0
  have hnd : ¬ P ^ a ∣ differentIdeal ℤ (𝓞 K) := by
    refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {(p : ℤ) ^ d})
      (P ^ a) Q ?_ x hxQ ?_
    · rw [← hQ, w087727, Ideal.map_span, Set.image_singleton]
      simp
    · rw [Ideal.mem_span_singleton, Algebra.intTrace_eq_trace]
      exact w592256
  have hna : n < a := by
    by_contra h
    push Not at h
    exact hnd ((pow_dvd_pow P h).trans hn)
  exact (pow_dvd_pow P hna.le).trans ⟨Q, hQ⟩

theorem w776094 (K : Type*) [Field K] [NumberField K] (m : ℕ)
    (w157548 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    differentIdeal ℤ (𝓞 K) ∣ Ideal.span {(m : 𝓞 K) ^ finrank ℚ K} := by
  classical
  have hD0 : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hD0]
  intro P hPprime
  rw [emultiplicity_le_emultiplicity_iff]
  intro n hn
  rcases Nat.eq_zero_or_pos n with h | hnpos
  · rw [h, pow_zero]
    exact one_dvd _
  have hP0 : P ≠ ⊥ := hPprime.ne_zero
  have hPi : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have w595136 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  obtain ⟨p, hp, w237598, hpP⟩ := w606610 P _ w595136 (Ideal.absNorm_mem P)
  have w883164 : P ∣ differentIdeal ℤ (𝓞 K) := (dvd_pow_self P hnpos.ne').trans hn
  have hpd : (p : ℤ) ∣ discr K := by
    have h := map_dvd Ideal.absNorm w883164
    rw [absNorm_differentIdeal K (𝓞 K)] at h
    exact Int.natCast_dvd.2 (w237598.trans h)
  refine (w464306 hp P hP0 hpP n hn).trans ?_
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact pow_dvd_pow_of_dvd (Nat.cast_dvd_cast (w157548 p hp hpd)) _

end w403962.w290609.v555161.w546240

namespace w403962.w290609.v555161
open w702762

open NumberField Module

theorem w419242 : w546240 := by
  intro K _ _ m _ w157548
  have h := map_dvd Ideal.absNorm (w546240.w776094 K m w157548)
  rw [absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_singleton] at h
  have hnorm : Algebra.norm ℤ ((m : 𝓞 K) ^ finrank ℚ K) = (m : ℤ) ^ finrank ℚ K ^ 2 := by
    rw [show (m : 𝓞 K) ^ finrank ℚ K = algebraMap ℤ (𝓞 K) ((m : ℤ) ^ finrank ℚ K) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank, ← pow_mul, sq]
  rw [hnorm] at h
  exact Int.natAbs_dvd_natAbs.1 h

end w403962.w290609.v555161
