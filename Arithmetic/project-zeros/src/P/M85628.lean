module

public import P.M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem v138150 : (1 : ℚ) < ℓ := by
  exact_mod_cast hℓ.out.one_lt

private theorem w748521 (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  unfold padicNorm; split_ifs
  · positivity
  · rfl

private theorem w809036 {a b : ℚ} (ha : padicNorm ℓ a ≤ (ℓ : ℚ) ^ (-m))
    (hb : padicNorm ℓ b ≤ (ℓ : ℚ) ^ (-k)) : padicNorm ℓ (a * b) ≤ (ℓ : ℚ) ^ (-(m + k)) := by
  rw [padicNorm.mul, neg_add, zpow_add₀ (zero_lt_one.trans v138150).ne']
  exact mul_le_mul ha hb (padicNorm.nonneg _) (by positivity)

namespace w614980

theorem mono (h : w614980 ℓ m S) (hk : k ≤ m) : w614980 ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ v138150.le (neg_le_neg hk))

theorem v847335 (h : Integral S) : w614980 ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  rw [hn, neg_zero, zpow_zero]
  exact padicNorm.of_int n

theorem v078602 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, w614980 ℓ m (t j)) :
    w614980 ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (by positivity)

theorem add {S' : (∀ v, X v) → ℚ} (h : w614980 ℓ m S) (h' : w614980 ℓ m S') : w614980 ℓ m (S + S') :=
  fun x => padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem v121055 {S' : (∀ v, X v) → ℚ} (h : w614980 ℓ m S) (h' : w614980 ℓ m S') : w614980 ℓ m (S - S') :=
  fun x => padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem w595371 (hS : w614980 ℓ m S) (hT : w614980 ℓ k T) : w614980 ℓ (m + k) (w595371 S T) := fun z =>
  w809036 (hS _) (hT _)

theorem w211746 (h : w614980 ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) :
    w614980 ℓ (m + k) (c • S) := fun x =>
  (w809036 hc (h x)).trans_eq (by rw [add_comm])

theorem smul (h : w614980 ℓ m S) (c : ℚ) : w614980 ℓ (m + padicValRat ℓ c) (c • S) :=
  h.w211746 (w748521 c)

theorem w125678 (h : w614980 ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ)
    (hS : ∀ x, S x = ∑ z, a x z * T z) : w614980 ℓ m S := fun x => by
  rw [hS x]
  refine padicNorm.sum_le' (fun z _ => ?_) (by positivity)
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem w488702 (h : w614980 ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    w614980 ℓ m (w488702 (fun v a b => (A v a b : ℚ)) T) :=
  h.w125678 (fun x y => ∏ v, A v (x v) (y v)) fun x => by simp [w357961.w488702]

theorem w545368 {b : ℕ} (h : w614980 ℓ b S) (hS : Integral S) (x : ∀ v, X v) :
    ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; ring⟩

end w614980

theorem w729974 (S : (∀ v, X v) → ℚ) : ∃ m, w614980 ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (w748521 _).trans
    (zpow_le_zpow_right₀ v138150.le (neg_le_neg (hm x)))⟩

theorem w519632 {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ}
    (h : ∀ j, w614980 ℓ (m j) (t j)) {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) :
    ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra! hc
  have h2 := w614980.v078602 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_iff.2 (hc j))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ v138150] at h2
  omega

private theorem w411024 {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ.out]
  intro hd
  have hn : padicNorm ℓ c.num = 1 := (padicNorm.int_eq_one_iff _).2 fun hnum =>
    hℓ.out.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.1 hnum) hd)
  have hden := (padicNorm.nat_lt_one_iff _).2 hd
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hn
  linarith [mul_le_of_le_one_left (padicNorm.nonneg (p := ℓ) (c.den : ℚ)) h]

theorem w614980.w078311 (h : w614980 ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ w614980 ℓ b (S - (M : ℚ) • S) := by
  obtain ⟨d, hd, w672845⟩ : ∃ d : ℕ, d.Coprime ℓ ∧ ∀ x, (S x).den ∣ d :=
    ⟨∏ x, (S x).den, Nat.Coprime.prod_left fun x _ => w411024 (by simpa using h x),
      fun x => dvd_prod_of_mem _ (mem_univ x)⟩
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he⟩ := (w672845 x).trans (dvd_pow_self d (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne')
    refine ⟨e * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]
    push_cast
    rw [← Rat.mul_den_eq_num (S x)]
    ring
  · have hc := (padicNorm.dvd_iff_norm_le (p := ℓ) (z := 1 - (d ^ (ℓ ^ b).totient : ℕ))).1
      (by simpa using Nat.modEq_iff_dvd.1 (Nat.ModEq.pow_totient (hd.pow_right b)))
    simpa [sub_mul] using h.w211746 hc x

end w357961.v174784
