import Mathlib
import P.M33870
import P.M96595
import P.M43736
import P.M46765

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem w214382 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (h : IsArithFrobAt (𝓞 K) σ Q) (n : ℕ) (x : 𝓞 L) :
    (σ ^ n) • x - x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n) ∈ Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : σ • ((σ ^ n) • x - x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n)) ∈ Q :=
      h.le_comap ih
    have h2 : σ • (x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n)) -
        (x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n)) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q :=
      h (x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n))
    have h3 : (σ ^ (n + 1)) • x - x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ (n + 1)) =
        σ • ((σ ^ n) • x - x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n)) +
        (σ • (x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n)) -
          (x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ n)) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) := by
      rw [pow_succ' σ n, mul_smul, pow_succ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) n, pow_mul,
        smul_sub]
      abel
    rw [h3]
    exact add_mem h1 h2

private theorem w111598 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    w484103 K L ψ (p ^ n) = (ψ (v254319 K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, w985646]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, w782079 ψ hpn hp0, ih, w737408 ψ hp hp0, pow_succ]

theorem w730726 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (ψ : Gal(L/K) →* ℂˣ) (P : Ideal (𝓞 L)) [P.IsMaximal]
    (w092302 : ¬ w988379 K L (P.under (𝓞 K))) :
    w484103 K L ψ (Ideal.relNorm (𝓞 K) P) = 1 := by
  set p := P.under (𝓞 K) with w218842
  have w527694 : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P p
  rw [hs]
  by_cases hp0 : p = ⊥
  · rw [hp0]
    rcases s with _ | s
    · rw [pow_zero, Ideal.one_eq_top, w985646]
    · rw [pow_succ, Ideal.mul_bot]
      rw [w484103, ← Ideal.zero_eq_bot, UniqueFactorizationMonoid.normalizedFactors_zero,
        Multiset.map_zero, Multiset.prod_zero]
  · rw [w111598 ψ w527694 hp0 s]
    have hF : IsArithFrobAt (𝓞 K) (v254319 K L p) P := w015166 hab w527694 w092302 P rfl
    have hcard : Nat.card (𝓞 L ⧸ P) = Nat.card (𝓞 K ⧸ p) ^ s := by
      have h := Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) P
      rw [hs, map_pow, Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
        Submodule.cardQuot_apply] at h
      exact h.symm
    have hq : 0 < Nat.card (𝓞 K ⧸ p) := hF.card_pos
    have hfin : Finite (𝓞 L ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    let := Ideal.Quotient.field P
    let := Fintype.ofFinite (𝓞 L ⧸ P)
    have hmem : v254319 K L p ^ s ∈ P.inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro x
      have h1 := w214382 (v254319 K L p) P hF s x
      have h2 : x ^ (Nat.card (𝓞 K ⧸ p) ^ s) - x ∈ P := by
        rw [← Ideal.Quotient.eq, map_pow, ← hcard, Nat.card_eq_fintype_card,
          FiniteField.pow_card]
      have h3 := add_mem h1 h2
      rwa [sub_add_sub_cancel] at h3
    rw [w715210 w092302 P rfl, Subgroup.mem_bot] at hmem
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hmem, map_one, Units.val_one]

theorem w979634 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ)
    {m : Ideal (𝓞 K)} (hm : ∀ p : Ideal (𝓞 K), p.IsMaximal → w988379 K L p → m ≤ p)
    {A : Ideal (𝓞 L)} (hA : A ≠ ⊥) (w106705 : IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 L)))) :
    w484103 K L ψ (Ideal.relNorm (𝓞 K) A) = 1 := by
  revert hA w106705
  refine UniqueFactorizationMonoid.induction_on_prime A ?_ ?_ ?_
  · intro hA
    exact absurd Ideal.zero_eq_bot hA
  · intro x hx _ _
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top, w985646]
  · intro B Q hB hQ ih _ w106705
    have w307765 : Q ≠ ⊥ := hQ.ne_zero
    have hQp : Q.IsPrime := (Ideal.prime_iff_isPrime w307765).mp hQ
    have w544475 : Q.IsMaximal := hQp.isMaximal w307765
    have w894379 : IsCoprime Q (m.map (algebraMap (𝓞 K) (𝓞 L))) := w106705.of_mul_left_left
    have hBc : IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 L))) := w106705.of_mul_left_right
    have w092302 : ¬ w988379 K L (Q.under (𝓞 K)) := by
      intro h
      have h1 : m ≤ Q.under (𝓞 K) := hm _ inferInstance h
      have h2 : m.map (algebraMap (𝓞 K) (𝓞 L)) ≤ Q := Ideal.map_le_iff_le_comap.mpr h1
      have h3 : Q ⊔ m.map (algebraMap (𝓞 K) (𝓞 L)) = ⊤ := Ideal.isCoprime_iff_sup_eq.mp w894379
      exact w544475.ne_top (top_le_iff.mp (h3 ▸ sup_le le_rfl h2))
    have hB0 : B ≠ ⊥ := hB
    have w293824 : Ideal.relNorm (𝓞 K) Q ≠ ⊥ := fun h => w307765 (Ideal.relNorm_eq_bot_iff.mp h)
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
    rw [map_mul, w782079 ψ w293824 hnB, ih hB0 hBc, w730726 hab ψ Q w092302,
      one_mul]

end

end w507089

end v648205
