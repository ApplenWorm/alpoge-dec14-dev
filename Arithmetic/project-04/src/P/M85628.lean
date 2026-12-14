module

public import P.M18939

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem v138150 : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt

private theorem w635724 (m : ℤ) : (0 : ℚ) < (ℓ : ℚ) ^ (-m) := zpow_pos (one_pos.trans v138150) _

private theorem w418557 (m k : ℤ) : (ℓ : ℚ) ^ (-(m + k)) = (ℓ : ℚ) ^ (-m) * (ℓ : ℚ) ^ (-k) := by
  rw [neg_add, zpow_add₀ (one_pos.trans v138150).ne']

private theorem w748521 (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_nonzero hc).le

namespace w614980

theorem mono (h : w614980 ℓ m S) (hk : k ≤ m) : w614980 ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ v138150.le (neg_le_neg hk))

theorem v847335 (h : Integral S) : w614980 ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simpa [hn] using padicNorm.of_int n

theorem v078602 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, w614980 ℓ m (t j)) :
    w614980 ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (w635724 m).le

theorem add {S' : (∀ v, X v) → ℚ} (h : w614980 ℓ m S) (h' : w614980 ℓ m S') : w614980 ℓ m (S + S') := fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem v121055 {S' : (∀ v, X v) → ℚ} (h : w614980 ℓ m S) (h' : w614980 ℓ m S') : w614980 ℓ m (S - S') := fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem w595371 (hS : w614980 ℓ m S) (hT : w614980 ℓ k T) : w614980 ℓ (m + k) (w595371 S T) := fun x => by
  rw [w595371, padicNorm.mul, w418557]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (w635724 m).le

theorem w211746 (h : w614980 ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) : w614980 ℓ (m + k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, padicNorm.mul, w418557]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (w635724 m).le

theorem smul (h : w614980 ℓ m S) (c : ℚ) : w614980 ℓ (m + padicValRat ℓ c) (c • S) := h.w211746 (w748521 c)

theorem w125678 (h : w614980 ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ) (hS : ∀ x, S x = ∑ z, a x z * T z) :
    w614980 ℓ m S := fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (w635724 m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem w488702 (h : w614980 ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    w614980 ℓ m (w488702 (fun v a b => (A v a b : ℚ)) T) :=
  h.w125678 (fun x z => ∏ v, A v (x v) (z v)) fun x => by simp [w488702]

theorem w545368 {b : ℕ} (h : w614980 ℓ b S) (hS : Integral S) (x : ∀ v, X v) : ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; rfl⟩

end w614980

theorem w729974 (S : (∀ v, X v) → ℚ) : ∃ m, w614980 ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (w748521 _).trans (zpow_le_zpow_right₀ v138150.le (neg_le_neg (hm x)))⟩

theorem w519632 {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ} (h : ∀ j, w614980 ℓ (m j) (t j))
    {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra hlt
  have := w614980.v078602 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ v138150] at this
  omega

private theorem w411024 {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum : padicNorm ℓ (c.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hnum
  have := (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum

theorem w614980.w078311 (h : w614980 ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ w614980 ℓ b (S - (M : ℚ) • S) := by
  set d := ∏ x, (S x).den
  have hd : d.Coprime (ℓ ^ b) :=
    (Nat.Coprime.prod_left fun x _ => w411024 (by simpa using h x)).pow_right b
  have hφ : (ℓ ^ b).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hk, Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd := padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.w211746 hdvd

end w357961.v174784
