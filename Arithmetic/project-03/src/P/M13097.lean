module
public import P.M19796

@[expose] public section

noncomputable section

namespace w439130.w611278.w264068

open w357961 w357961.w560388.w846893 MvPolynomial w439130

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def w593185 (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (w593185 E δ₀ j F) - (2 * j : A) * E δ₀ * w593185 E δ₀ j F

def w607582 (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * w593185 E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem w586535 (j : ℕ) (F G : A) :
    w593185 E δ₀ j (F + G) = w593185 E δ₀ j F + w593185 E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [w593185, ih, map_add]
    ring

theorem w915622 {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    w593185 E δ₀ j (s * F) = s * w593185 E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [w593185, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem w963169 (F G : A) :
    w607582 p E δ₀ ρ (F + G) = w607582 p E δ₀ ρ F + w607582 p E δ₀ ρ G := by
  simp only [w607582, w586535, mul_add, smul_add, Finset.sum_add_distrib]

theorem w658617 (j : ℕ) : w593185 E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [w593185, ih, map_zero, mul_zero, sub_zero]

theorem w969916 {β : Type} (s : Finset β) (f : β → A) :
    w607582 p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, w607582 p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w607582, w658617]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, w963169, ih]

theorem w913685 {s : A} (hs : E s = 0) (F : A) :
    w607582 p E δ₀ ρ (s * F) = s * w607582 p E δ₀ ρ F := by
  simp only [w607582, Finset.mul_sum, w915622 E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem w127757 (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (w607582 p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [w607582, map_sum, Finset.sum_eq_single 0]
  · simp [w593185]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem w843409 (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    w593185 E δ₀ (j + 1) (ρ * F) =
      ρ * w593185 E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * w593185 E δ₀ j F := by
  induction j with
  | zero =>
    simp only [w593185, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : w593185 E δ₀ (j + 1) F =
        δ₀ * E (w593185 E δ₀ j F) - (2 * j : A) * E δ₀ * w593185 E δ₀ j F := rfl
    have hL : w593185 E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (w593185 E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * w593185 E δ₀ (j + 1) (ρ * F) := rfl
    have hR : w593185 E δ₀ (j + 1 + 1) F = δ₀ * E (w593185 E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * w593185 E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem w639809 [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    w607582 p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * w593185 E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * w593185 E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        w593185 E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, w593185, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), w843409 E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have w462571 : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * w593185 E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            w593185 E δ₀ m F) := by
        rw [← hfac, mul_smul, ← w462571]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * w593185 E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            w593185 E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [w607582, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (w560912 : ℝ → Submodule K A)

theorem w663007
    (hmul : ∀ a b x y, x ∈ w560912 a → y ∈ w560912 b → x * y ∈ w560912 (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ w560912 b) (hx : x ∈ w560912 a) (n : ℕ) : y ^ n * x ∈ w560912 (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem w040578
    (hmul : ∀ a b x y, x ∈ w560912 a → y ∈ w560912 b → x * y ∈ w560912 (a + b))
    (hmono : ∀ a b, a ≤ b → w560912 a ≤ w560912 b) {c e d : ℝ}
    (hδ : δ₀ ∈ w560912 c) (hE : ∀ a x, x ∈ w560912 a → E x ∈ w560912 (a + e)) {F : A} (hF : F ∈ w560912 d)
    (j : ℕ) : w593185 E δ₀ j F ∈ w560912 (d + j * (c + e)) := by
  induction j with
  | zero => simp only [w593185, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [w593185]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * w593185 E δ₀ j F) ∈
          w560912 (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * w593185 E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * w593185 E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem w900505
    (hmul : ∀ a b x y, x ∈ w560912 a → y ∈ w560912 b → x * y ∈ w560912 (a + b))
    (hmono : ∀ a b, a ≤ b → w560912 a ≤ w560912 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ w560912 c) (hρ : ρ ∈ w560912 r) (hE : ∀ a x, x ∈ w560912 a → E x ∈ w560912 (a + e)) {F : A}
    (hF : F ∈ w560912 d) : w607582 p E δ₀ ρ F ∈ w560912 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold w607582
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have w070888 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := w040578 (E := E) (δ₀ := δ₀) (w560912 := w560912) hmul hmono hδ hE hF j
  have h1 := w663007 w560912 hmul hδ hG (2 * (p - 1 - j))
  have w373120 : -ρ ∈ w560912 r := Submodule.neg_mem _ hρ
  have h2 := w663007 w560912 hmul w373120 h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast w070888
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub w070888]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem w061814 (w499485 : E ρ = δ₀) (w784983 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ w560912 a → y ∈ w560912 b → x * y ∈ w560912 (a + b))
    (hmono : ∀ a b, a ≤ b → w560912 a ≤ w560912 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ w560912 c) (hρ : ρ ∈ w560912 r) (hE : ∀ a x, x ∈ w560912 a → E x ∈ w560912 (a + e)) {F : A}
    (hF : F ∈ w560912 d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ w560912 (d + j * (r + 2 * c + e)) ∧
      w593185 E δ₀ j (ρ₁ * F) = ρ₁ * w593185 E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [w593185]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := w593185 E δ₀ j F with w281082
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨w556062, w356727⟩ := hY (by omega)
    have hG := w040578 (E := E) (δ₀ := δ₀) (w560912 := w560912) hmul hmono hδ hE hF j
    rw [← w281082] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := w663007 w560912 hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ w556062)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ w556062)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) w556062)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have w694113 : p - 1 = m + j := by omega
      rw [e1] at w356727
      rw [e2]
      simp only [w593185]
      rw [w356727, ← w281082, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        w784983, w499485, w694113, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem w255233 (w499485 : E ρ = δ₀)
    (w784983 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ w560912 a → y ∈ w560912 b → x * y ∈ w560912 (a + b))
    (hmono : ∀ a b, a ≤ b → w560912 a ≤ w560912 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ w560912 c) (hρ : ρ ∈ w560912 r) (hE : ∀ a x, x ∈ w560912 a → E x ∈ w560912 (a + e)) {F : A}
    (hF : F ∈ w560912 d) : ∃ Y ∈ w560912 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      w607582 p E δ₀ ρ (ρ₁ * F) = ρ₁ * w607582 p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => w061814 p E δ₀ ρ ρ₁ w560912 w499485 w784983 hmul hmono hc he hr hδ hρ
    hE hF j
  choose w702952 w179044 using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * w702952 j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have w070888 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨w556062, -⟩ := w179044 j (by omega)
    have h1 := w663007 w560912 hmul hδ w556062 (2 * (p - 1 - j))
    have w114894 : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * w702952 j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * w702952 j) := by
      rw [Algebra.smul_def]; simp
    rw [w114894]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast w070888
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub w070888]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold w607582
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have w070888 : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, w356727⟩ := w179044 j w070888
    rw [w356727, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have w462571 : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel w070888]
    rw [w462571, neg_pow]
    ring

end Taylor

end w439130.w611278.w264068
