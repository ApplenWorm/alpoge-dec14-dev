module
public import P.M92800

@[expose] public section

namespace w387988

open Polynomial

variable {L : Type} [Field L]

private def w033770 (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma w368461 (Ψ q : L[X]) : w033770 Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma w033770.add {Ψ : L[X]} {r s : RatFunc L} (hr : w033770 Ψ r) (hs : w033770 Ψ s) :
    w033770 Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma w033770.mul {Ψ : L[X]} {r s : RatFunc L} (hr : w033770 Ψ r) (hs : w033770 Ψ s) :
    w033770 Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma w033770.v480196 {Ψ : L[X]} {r : RatFunc L} (hr : w033770 Ψ r) : w033770 Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma w033770.v121055 {Ψ : L[X]} {r s : RatFunc L} (hr : w033770 Ψ r) (hs : w033770 Ψ s) :
    w033770 Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.v480196

private lemma w033770.pow {Ψ : L[X]} {r : RatFunc L} (hr : w033770 Ψ r) (m : ℕ) :
    w033770 Ψ (r ^ m) := by
  induction m with
  | zero => simpa using w368461 Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma w244977 (Ψ : L[X]) (c : L) : w033770 Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact w368461 Ψ _

private lemma w079831 (Ψ : L[X]) : w033770 Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact w368461 Ψ _

private lemma w260518 {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    w033770 Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have w713276 : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ w713276, one_mul]

private lemma w516352 {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, w033770 Ψ (f k)) : w033770 Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (w033770 Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using w368461 Ψ 0) h

private lemma w033770.v712382 {Ψ : L[X]} {r s : RatFunc L} (hr : w033770 Ψ r) (h : r = s) :
    w033770 Ψ s :=
  h ▸ hr

private lemma w845487 (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    w033770 Ψ (OfNat.ofNat m : RatFunc L) :=
  (w368461 Ψ (OfNat.ofNat m : L[X])).v712382 (map_ofNat _ m)

private lemma w699016 (A B : L) (p : ℕ) (x : ℕ → L) :
    w033770 (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (w091525 A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, w033770 Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact w260518 (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have w157548 : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), w033770 Ψ c →
      w033770 Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : w033770 Ψ (w685134 A B p x) := by
    unfold w685134
    refine (w079831 Ψ).add (w516352 _ _ fun k hk => ?_)
    exact ((w157548 k hk _ 1 (w244977 Ψ _)).v712382 (by rw [pow_one])).add
      (w157548 k hk _ 2 ((w845487 Ψ 2).mul (w244977 Ψ _)))
  have hI' : w033770 Ψ (w719564 (w685134 A B p x)) := by
    rw [w497397]
    refine (w368461 Ψ 1 |>.v712382 (by simp)).add (w516352 _ _ fun k hk => ?_)
    exact (w157548 k hk _ 2 (w244977 Ψ _).v480196).v121055
      (w157548 k hk _ 3 ((w845487 Ψ 4).mul (w244977 Ψ _)))
  have hf : w033770 Ψ (w767112 A B) := by
    unfold w767112
    exact (((w079831 Ψ).pow 3).add ((w244977 Ψ A).mul (w079831 Ψ))).add (w244977 Ψ B)
  unfold w091525
  exact (hf.mul (hI'.pow 2)).v121055 ((((hI.pow 3).add ((w244977 Ψ _).mul hI))).add
    (w244977 Ψ _))

theorem w824584 (A B : L) (p : ℕ) (x : ℕ → L)
    (w937357 : ∀ k ∈ Finset.Ico 1 p, (w091525 A B p x).denom.eval (x k) ≠ 0)
    (w795580 : (w091525 A B p x).num.degree < (w091525 A B p x).denom.degree) :
    w091525 A B p x = 0 := by
  set D := w091525 A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := w699016 A B p x
  have w358223 : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have w639494 : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr w358223
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd w358223).mpr ⟨q, (eq_div_iff w639494).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact w937357 k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at w795580
  have hnum : D.num = 0 := by
    by_contra w713276
    exact absurd (Polynomial.zero_le_degree_iff.mpr w713276) (not_le.mpr w795580)
  exact RatFunc.num_eq_zero_iff.mp hnum

end w387988
