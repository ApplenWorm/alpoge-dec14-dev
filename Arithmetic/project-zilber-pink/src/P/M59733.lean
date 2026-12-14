import Mathlib
import P.M61624

set_option autoImplicit false

namespace w581521.w608183
open Matrix

theorem w102551 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : w779333 v r A) (hr : r ≤ r') : w779333 v r' A := fun i j => (h i j).trans hr

theorem w205849 {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ w239942)).trans h2

theorem w701932 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    w943703 L (w972854 l) r ≤ w943703 L (w972854 l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨w747348, w583709⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, w102551 a2 h⟩, ⟨w747348, w102551 w583709 h⟩⟩⟩

theorem w399516 {n l : ℕ} [Fact l.Prime] (m : ℕ) (r : ℝ) (k t : GL (Fin n) ℚ_[l])
    (hk : w779333 (w972854 l) |r| (k.1 - 1)) (ht : w488775 (w972854 l) ((l : ℝ) ^ m) t) :
    w779333 (w972854 l) ((l : ℝ) ^ m * |r| * (l : ℝ) ^ m) ((t⁻¹ * k * t).1 - 1) := by
  have e : (t⁻¹ * k * t).1 - 1 = (t⁻¹).1 * (k.1 - 1) * t.1 := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]
  rw [e]
  exact (ht.2.mul hk (by positivity) (abs_nonneg r)).mul ht.1 (by positivity) (by positivity)

theorem w121908 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m)
    (k t : GL (Fin n) ℚ_[l]) (hk : k ∈ w943703 L (w972854 l) ((l : ℝ) ^ (3 * m))⁻¹) (w449538 : t ∈ G L ℚ_[l])
    (ht : w488775 (w972854 l) ((l : ℝ) ^ m) t) : t⁻¹ * k * t ∈ w513889 L l := by
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have val : (l : ℝ) ^ m * |((l : ℝ) ^ (3 * m))⁻¹| * (l : ℝ) ^ m = ((l : ℝ) ^ m)⁻¹ := by
    rw [abs_of_nonneg (by positivity), show 3 * m = m + m + m by ring, pow_add, pow_add]
    have : (0 : ℝ) < (l : ℝ) ^ m := by positivity
    field_simp
  have base : ∀ k' ∈ w943703 L (w972854 l) ((l : ℝ) ^ (3 * m))⁻¹,
      w779333 (w972854 l) 1 (t⁻¹ * k' * t).1 ∧ w779333 (w972854 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) := by
    intro k' hk'
    obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hk'
    obtain ⟨⟨_, a2⟩, _⟩ := (Submonoid.mem_units_iff _ _).1 hu
    have b := w399516 m _ k' t a2 ht
    rw [val] at b
    have b' : w779333 (w972854 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) :=
      w102551 b (by rw [abs_of_nonneg (norm_nonneg _)]; exact w205849 m h3)
    refine ⟨?_, b'⟩
    have : (t⁻¹ * k' * t).1 = 1 + ((t⁻¹ * k' * t).1 - 1) := by abel
    rw [this]
    exact w779333.add w770000 (w102551 b (inv_le_one_of_one_le₀ (one_le_pow₀ w239942)))
  have w009056 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hk).1
  refine Subgroup.mem_inf.2 ⟨(G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem ((G L ℚ_[l]).inv_mem w449538) w009056) w449538,
    (Submonoid.mem_units_iff _ _).2 ⟨base k hk, ?_⟩⟩
  rw [show (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t by group]
  exact base k⁻¹ ((w943703 L (w972854 l) _).inv_mem hk)

theorem w230720 : w848034 := by
  intro n L l _ δ w t e m ht hb h3
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have w449538 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 ht).1
  have w674330 : ((l : ℝ) ^ (3 * m))⁻¹ ≤ ((l : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w239942 (by omega))
  have a3 : |((l : ℝ) ^ (3 * m))⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact w674330.trans (w205849 m h3)
  have a1 : |((l : ℝ) ^ m)⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact w205849 m h3
  refine ⟨⟨le_rfl, w701932 L a3, w701932 L a1, w449538, hb⟩, ?_, ?_⟩
  · refine ⟨{(QuotientGroup.mk (1 : w872068 n l) : w872068 n l ⧸ w513889 L l)}, (Finset.card_singleton _).le, ?_, ?_⟩
    · intro k hk o ho
      rw [Finset.mem_singleton] at ho ⊢
      subst ho
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa using (w513889 L l).inv_mem (Subgroup.mem_inf.1 hk).1
    · intro k hk
      have c := w121908 L m h3 k t hk w449538 hb
      refine ⟨t, ht, ?_, 1, (w896646 L ℚ_[l]).one_mem, by simpa using c⟩
      rw [Finset.mem_singleton, QuotientGroup.eq]
      simpa using (w513889 L l).inv_mem c
  · refine ⟨{1}, Finset.card_singleton _, ?_⟩
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    refine ⟨(w943703 L (w972854 l) _).one_mem, ⟨1, (w896646 L ℚ_[l]).one_mem, by simp⟩, ?_⟩
    intro k' hk' _ _ _ _
    rw [Finset.mem_singleton] at hk'
    exact hk'.symm

end w581521.w608183
