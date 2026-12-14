module

public import P.M10332

@[expose] public section

namespace w387988

open Finset

section Circle

variable {n : ℝ} [Fact (0 < n)]

private theorem w386102 {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ n / 2) :
    ‖(x : AddCircle n)‖ = x := by
  have hn : (0 : ℝ) < n := Fact.out
  rw [(AddCircle.norm_coe_eq_abs_iff n hn.ne').2 (by rwa [abs_of_nonneg h0, abs_of_pos hn]),
    abs_of_nonneg h0]

private theorem w735705 {t α : ℝ} (w846707 : 0 ≤ t) (ht : t ≤ n / 2) (hα0 : 0 ≤ α)
    (hα : α ≤ n / 2) : ‖((t - α : ℝ) : AddCircle n)‖ = |t - α| := by
  have hn : (0 : ℝ) < n := Fact.out
  rw [AddCircle.norm_coe_eq_abs_iff n hn.ne', abs_of_pos hn, abs_le]
  constructor <;> linarith

private theorem w966430 {t α : ℝ} (w846707 : 0 ≤ t) (ht : t ≤ n / 2) (hα0 : 0 ≤ α)
    (hα : α ≤ n / 2) : ‖((t + α : ℝ) : AddCircle n)‖ = min (t + α) (n - (t + α)) := by
  rcases le_or_gt (t + α) (n / 2) with h | h
  · rw [w386102 (by linarith) h, min_eq_left (by linarith)]
  · have hshift : ((t + α : ℝ) : AddCircle n) = ((-(n - (t + α)) : ℝ) : AddCircle n) := by
      rw [show -(n - (t + α)) = t + α - n by ring, AddCircle.coe_sub, AddCircle.coe_period,
        sub_zero]
    rw [hshift, AddCircle.coe_neg, norm_neg, w386102 (by linarith) (by linarith),
      min_eq_right (by linarith)]

private theorem w873314 (x : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ n / 2) :
    ({‖((x + α : ℝ) : AddCircle n)‖, ‖((x - α : ℝ) : AddCircle n)‖} : Multiset ℝ) =
      {|‖(x : AddCircle n)‖ - α|,
        min (‖(x : AddCircle n)‖ + α) (n - (‖(x : AddCircle n)‖ + α))} := by
  have hn : (0 : ℝ) < n := Fact.out
  set y := x - round (n⁻¹ * x) * n with hy
  have hxy : (x : AddCircle n) = (y : AddCircle n) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨round (n⁻¹ * x), by rw [zsmul_eq_mul, hy]; ring⟩
  have hnorm : ‖(x : AddCircle n)‖ = |y| := AddCircle.norm_eq n
  have w117673 : |y| ≤ n / 2 := by
    simpa [hnorm, abs_of_pos hn] using
      AddCircle.norm_le_half_period n (x := (x : AddCircle n)) hn.ne'
  rw [hnorm, AddCircle.coe_add, AddCircle.coe_sub, hxy]
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at w117673 ⊢
    rw [← AddCircle.coe_add, ← AddCircle.coe_sub, w966430 h w117673 hα0 hα,
      w735705 h w117673 hα0 hα, Multiset.pair_comm]
  · rw [abs_of_neg h] at w117673 ⊢
    have h1 : (y : AddCircle n) + α = ((-(-y - α) : ℝ) : AddCircle n) := by
      rw [← AddCircle.coe_add]; congr 1; ring
    have h2 : (y : AddCircle n) - α = ((-(-y + α) : ℝ) : AddCircle n) := by
      rw [← AddCircle.coe_sub]; congr 1; ring
    rw [h1, h2, AddCircle.coe_neg, AddCircle.coe_neg, norm_neg, norm_neg,
      w735705 (by linarith) w117673 hα0 hα,
      w966430 (by linarith) w117673 hα0 hα]

end Circle

private theorem w911045 {a b c : ℝ} (h : ({a, b} : Multiset ℝ) = {c, b}) : a = c := by
  rw [Multiset.pair_comm a, Multiset.pair_comm c] at h
  simpa using (Multiset.cons_inj_right b).1 h

private theorem w700082 (q : ℕ) :
    ∑ r ∈ range (2 * q + 1), min r (2 * q + 1 - r) = q * (q + 1) := by
  have w800715 : ∑ r ∈ range (q + 1), min r (2 * q + 1 - r) = ∑ r ∈ range (q + 1), r :=
    sum_congr rfl fun r hr => min_eq_left (by rw [mem_range] at hr; omega)
  have w539582 : ∑ r ∈ Ico (q + 1) (2 * q + 1), min r (2 * q + 1 - r) = ∑ r ∈ range (q + 1), r := by
    rw [sum_Ico_eq_sum_range, show 2 * q + 1 - (q + 1) = q by omega, sum_range_succ', add_zero]
    refine Eq.trans (sum_congr rfl fun k hk => ?_) (sum_range_reflect (fun k => k + 1) q)
    rw [mem_range] at hk
    omega
  rw [← sum_range_add_sum_Ico _ (by omega : q + 1 ≤ 2 * q + 1), w800715, w539582, ← two_mul,
    mul_comm, sum_range_id_mul_two]
  simp [mul_comm]

theorem w247395 : w436473 := by
  intro n p i hn hp hp3 h0 hp0 h1 w860464 hrec
  have : Fact (0 < n) := ⟨hn⟩
  have hd : ∀ k : ℕ, i k = ‖((k * i 1 : ℝ) : AddCircle n)‖ ∧
      i (k + 1) = ‖(((k + 1 : ℕ) * i 1 : ℝ) : AddCircle n)‖ := by
    intro k
    induction k with
    | zero => simpa [h0] using (w386102 h1 w860464).symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have w081924 : ((k + 1 : ℕ) * i 1 + i 1 : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) * i 1 := by
        push_cast
        ring
      have hsub : ((k + 1 : ℕ) * i 1 - i 1 : ℝ) = k * i 1 := by
        push_cast
        ring
      have h := hrec k
      rw [ih.2, ← w873314 _ h1 w860464, w081924, hsub, ← ih.1] at h
      exact w911045 h
  have hi : ∀ k : ℕ, i k = ‖((k * i 1 : ℝ) : AddCircle n)‖ := fun k => (hd k).1
  have w718960 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff n).1 (norm_eq_zero.1 ((hi p).symm.trans hp0))
  rw [zsmul_eq_mul] at hz
  have w333658 : (0 : ℝ) ≤ z := nonneg_of_mul_nonneg_left (hz ▸ by positivity) hn
  lift z to ℕ using by exact_mod_cast w333658 with m
  push_cast at hz
  have hα : i 1 = m / p * n := by field_simp; linarith
  have w271595 : 2 * m ≤ p := by
    have : (2 * m : ℝ) * n ≤ p * n := by nlinarith
    exact_mod_cast le_of_mul_le_mul_right this hn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl fun k => by rw [hi, hα]; simp
  right
  have hmp : m < p := by omega
  have hik : ∀ k : ℕ, i k = n * ((min (k * m % p) (p - k * m % p) : ℕ) / p) := by
    intro k
    rw [hi, hα, ← AddCircle.norm_div_natCast]
    congr 2
    push_cast
    ring
  have hcop : Nat.gcd p m = 1 :=
    Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hm hmp))
  have hnd : ∀ k ∈ Ico 1 p, k * m % p ≠ 0 := by
    intro k hk h
    rw [mem_Ico] at hk
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h'
    · exact Nat.not_dvd_of_pos_of_lt hm hmp h'
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨fun k hk => ?_, ?_⟩
  · have hr := hnd k hk
    have hlt : k * m % p < p := Nat.mod_lt _ hp.pos
    have hpos : (0 : ℝ) < (min (k * m % p) (p - k * m % p) : ℕ) := by
      exact_mod_cast (by omega : 0 < min (k * m % p) (p - k * m % p))
    have htwo : 2 * (min (k * m % p) (p - k * m % p) : ℕ) < (p : ℝ) := by
      exact_mod_cast (by omega : 2 * min (k * m % p) (p - k * m % p) < p)
    rw [hik k]
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_div_iff₀ w718960 two_pos]
    nlinarith
  · have hinj : Set.InjOn (fun k => k * m % p) (Ico 1 p) := by
      intro x hx y hy h
      rw [coe_Ico, Set.mem_Ico] at hx hy
      have := Nat.ModEq.cancel_right_of_coprime hcop (h : x * m ≡ y * m [MOD p])
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at this
    have w102701 : (Ico 1 p).image (fun k => k * m % p) = Ico 1 p := by
      refine eq_of_subset_of_card_le (fun r hr => ?_) (card_image_of_injOn hinj).ge
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hr
      exact mem_Ico.2 ⟨Nat.pos_of_ne_zero (hnd k hk), Nat.mod_lt _ hp.pos⟩
    have w063764 : ∑ k ∈ Ico 1 p, min (k * m % p) (p - k * m % p) =
        ∑ r ∈ range p, min r (p - r) := by
      rw [← sum_image (f := fun r => min r (p - r)) hinj, w102701, range_eq_Ico,
        sum_eq_sum_Ico_succ_bot hp.pos]
      simp
    simp_rw [hik]
    rw [← mul_sum, ← sum_div, ← Nat.cast_sum, w063764, hq, w700082]
    push_cast
    field_simp
    ring

end w387988
