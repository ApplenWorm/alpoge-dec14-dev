module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

open scoped NumberField

open Polynomial

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem w505559 (θ : 𝓞 K) (h : RingOfIntegers.exponent θ ≠ 0) :
    (RingOfIntegers.exponent θ : 𝓞 K) ∈ conductor ℤ θ := by
  have hpos : 0 < sInf {d : ℕ | 0 < d ∧ (d : 𝓞 K) ∈ conductor ℤ θ} := by
    rw [← RingOfIntegers.exponent_eq_sInf]
    exact Nat.pos_of_ne_zero h
  have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  rw [← RingOfIntegers.exponent_eq_sInf] at hmem
  exact hmem.2

theorem w462819 (θ : 𝓞 K) {q : Ideal (𝓞 K)} [q.IsMaximal] {l : ℕ} (hl : l.Prime)
    (hlq : (l : 𝓞 K) ∈ q) (w354342 : ¬ l ∣ RingOfIntegers.exponent θ) {n : ℤ}
    (hn : (n : 𝓞 K) - θ ∈ q) :
    Ideal.absNorm q = l := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  set m := RingOfIntegers.exponent θ with hm
  have hm0 : m ≠ 0 := fun h => w354342 (h ▸ dvd_zero l)
  have w500537 := w505559 θ hm0
  have hcop : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hl).mpr w354342
  have w358853 : (l : ℤ) * Nat.gcdA l m + (m : ℤ) * Nat.gcdB l m = 1 := by
    have h := Nat.gcd_eq_gcd_ab l m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let π := Ideal.Quotient.mk q
  have w308160 : (l : 𝓞 K ⧸ q) = 0 := by
    rw [← map_natCast π l]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hlq
  have hmb : (m : 𝓞 K ⧸ q) * (Nat.gcdB l m : 𝓞 K ⧸ q) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 K ⧸ q)) w358853
    simpa [w308160] using h
  have hθ : π θ = (n : 𝓞 K ⧸ q) := by
    rw [← map_intCast π n]
    exact (Ideal.Quotient.eq.mpr hn).symm
  have hsurj : ∀ y : 𝓞 K ⧸ q, ∃ k : ℤ, (k : 𝓞 K ⧸ q) = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : (m : 𝓞 K) * x ∈ Algebra.adjoin ℤ {θ} := w500537 x
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨P, hP⟩ := hx
    refine ⟨Nat.gcdB l m * P.eval n, ?_⟩
    have w773064 : π (aeval θ P) = ((P.eval n : ℤ) : 𝓞 K ⧸ q) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk ℤ, ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, hθ,
        ← eq_intCast (algebraMap ℤ (𝓞 K ⧸ q)), aeval_algebraMap_apply_eq_algebraMap_eval,
        eq_intCast]
    have hPx : π (aeval θ P) = (m : 𝓞 K ⧸ q) * π x := by
      rw [show (aeval θ) P = (m : 𝓞 K) * x from hP, map_mul, map_natCast]
    rw [Int.cast_mul, ← w773064, hPx, ← mul_assoc, mul_comm _ (m : 𝓞 K ⧸ q), hmb, one_mul]
  have : CharP (𝓞 K ⧸ q) l := (CharP.charP_iff_prime_eq_zero hl).mpr w308160
  let f : ZMod l →+* 𝓞 K ⧸ q := ZMod.castHom (dvd_refl l) (𝓞 K ⧸ q)
  have hbij : Function.Bijective f := by
    refine ⟨f.injective, fun y => ?_⟩
    obtain ⟨k, rfl⟩ := hsurj y
    exact ⟨k, map_intCast f k⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    ← Nat.card_congr (RingEquiv.ofBijective f hbij).toEquiv, Nat.card_zmod]
