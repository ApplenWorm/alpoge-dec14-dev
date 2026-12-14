import P.M49028

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w491026

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem w354537 {v : v973332 dep} {k : ℕ} {a : v174850 dep} (ha : a ∈ ((X v ^ k : v129527 K dep)).support) :
    v957260 p 1 a = k * w269440 p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem w579604 {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 γ) : Q ∈ w271546 p dep K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

def w057773 {n : ℕ} (hn : 0 < n) (l : ι) : v973332 fun _ : ι => n := ⟨(l, 0), hn⟩

theorem w034635 {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * w269440 p (w057773 hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [w269440, w057773, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem w110451 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : v174850 fun _ : ι => n}
    (ha : a ∈ ((X (w057773 hn l) ^ (p ^ (n - 1) * t) : v129527 K fun _ : ι => n)).support) : v957260 p 1 a = t := by
  rw [w354537 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, w034635, mul_one]

theorem w936608 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (w057773 hn l) ^ p ^ (n - 1) : v129527 K fun _ : ι => n) ∈ w271546 p (fun _ : ι => n) K 1 1 := by
  refine w606670.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [w110451 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem w744804 (hn : 0 < n) (l : ν) :
    w199037 p (fun _ : ν => n) (w080701.w702044 p) (X l) = X (w057773 hn l) ^ p ^ (n - 1) := by
  simp [w199037, w317477, w057773, hn]

theorem w819014 (hn : 0 < n) (m : v608917 p) (a b c : ν) :
    (eval₂ (WittVector.map C) (w317477 p (fun _ : ν => n) (w080701.w702044 p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (w057773 hn a) - X (w057773 hn b) * X (w057773 hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, w317477, w057773, hn]

theorem w510676 {γ : ℝ} (N : ℕ) {Q : v129527 (w080701.w702044 p) fun _ : ν => n}
    (hQ : Q ∈ w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 γ) :
    (N : v129527 (w080701.w702044 p) fun _ : ν => n) * Q ∈ w271546 p (fun _ : ν => n) (w080701.w702044 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem w439203 (hn : 0 < n) (r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (w256465 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ w783971 p (w080701.w702044 p) n k' r := by
  rw [← pow_mul, w783971]
  refine ⟨X (w057773 hn i) ^ (p ^ (n - 1) * t), ⟨w910113.2 fun a ha => ?_, w606670.2 fun a ha => ?_⟩, ?_⟩
  · rw [w110451 hn i t ha]; exact_mod_cast ht
  · rw [w110451 hn i t ha]; exact_mod_cast w256465
  · change ev (w080701.w702044 p) (fun _ : κ => n) r (X (w057773 hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end w491026

open w491026 in
theorem w547455 : w491026 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [w744804 hn a, w744804 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (w057773 hn a) - X (w057773 hn b) * X (w057773 hn c) := by
    rw [hr, w819014 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have w613992 : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (w057773 hn a) ^ p ^ (n - 1) -
      X (w057773 hn b) ^ p ^ (n - 1) * X (w057773 hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (w057773 hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (w057773 hn b) ^ p ^ (n - 1) * X (w057773 hn c) ^ p ^ (n - 1)) := by
    rw [w613992, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have w111155 : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := w936608 (p := p) (K := w080701.w702044 p) hn b
  have hc := w936608 (p := p) (K := w080701.w702044 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | w846707
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : v129527 (w080701.w702044 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine w579604 ?_ (w294710 (w510676 _ (w539713 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : v129527 (w080701.w702044 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (w439203 hn r i w846707 (k' := k') (by omega))) ?_
    refine w579604 ?_ (w294710 (w510676 _ (w539713 (w294710 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub w111155] at this ⊢
    linarith
end w439130.w906888.w735106.v105787
