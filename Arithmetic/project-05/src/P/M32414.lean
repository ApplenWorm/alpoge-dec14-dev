module
public import P.M65462

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

open scoped Nat

namespace w025231

private lemma w998234 {e n : ℕ} {K S Z r C T F : ℝ} (w512847 : 1 ≤ Z) (hS : 0 ≤ S)
    (hr₀ : 0 ≤ r) (hr : r ≤ S * Z ^ e) (hC : 1 ≤ C) (hT : 0 ≤ T) (hF₀ : 0 ≤ F)
    (hF : C * F ≤ Z ^ (e + 2) + r)
    (hK : Z ^ (e + 2) ≤ K * (Z * r * C * T ^ n) ^ (1 + 1 / ((e + 2 : ℕ) : ℝ))) :
    F ≤ (1 + S) * (K ^ (e + 2) * (S * C) ^ (e + 3)) ^ (e + 2) *
      (T ^ ((e + 3) * (e + 2))) ^ n := by
  have w901225 : 0 < Z := one_pos.trans_le w512847
  have w640087 : 0 ≤ Z * r * C * T ^ n := by positivity
  have hK₀ : 0 ≤ K := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le
      (Real.rpow_nonneg w640087 (1 + 1 / ((e + 2 : ℕ) : ℝ)))
    linarith [pow_pos w901225 (e + 2)]
  have w462571 : ((Z * r * C * T ^ n) ^ (1 + 1 / ((e + 2 : ℕ) : ℝ))) ^ (e + 2) =
      (Z * r * C * T ^ n) ^ (e + 3) := by
    rw [← Real.rpow_mul_natCast w640087, ← Real.rpow_natCast _ (e + 3)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hK (e + 2)
  rw [mul_pow, w462571] at h₁
  have h₂ : Z * Z ^ ((e + 1) * (e + 3)) ≤
      K ^ (e + 2) * (S * C) ^ (e + 3) * (T ^ (e + 3)) ^ n * Z ^ ((e + 1) * (e + 3)) :=
    calc Z * Z ^ ((e + 1) * (e + 3)) = (Z ^ (e + 2)) ^ (e + 2) := by ring
      _ ≤ K ^ (e + 2) * (Z * r * C * T ^ n) ^ (e + 3) := h₁
      _ ≤ K ^ (e + 2) * (Z * (S * Z ^ e) * C * T ^ n) ^ (e + 3) := by gcongr
      _ = _ := by ring
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity)
  have w886162 : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ w512847 (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC
    _ ≤ (1 + S) * Z ^ (e + 2) := by nlinarith
    _ ≤ (1 + S) * (K ^ (e + 2) * (S * C) ^ (e + 3) * (T ^ (e + 3)) ^ n) ^ (e + 2) := by
        gcongr
    _ = _ := by ring

private lemma w157127 (D : Finset ℕ) (k x : ℕ) (σ : ℤ) :
    ∏ d ∈ D, ((k : ℤ) * x + σ + ((k : ℤ) * d - σ)) =
      (k : ℤ) ^ D.card * ((∏ d ∈ D, (x + d) : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun d _ => by ring

private lemma w552976 {D : Finset ℕ} {k : ℕ} (hk : D.card = k) :
    ∑ d ∈ D, ((k : ℤ) * d - ∑ d ∈ D, (d : ℤ)) = 0 := by
  subst hk
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, sub_self]

private lemma w762616 {D : Finset ℕ} {m k : ℕ} (hD : D ⊆ Finset.range (m + 1))
    (hk : D.card = k) {d : ℕ} (hd : d ∈ D) :
    |(k : ℤ) * d - ∑ d ∈ D, (d : ℤ)| ≤ (k : ℤ) * m := by
  subst hk
  have hle : ∀ a ∈ D, a ≤ m := fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hD ha))
  have hσ : ∑ a ∈ D, a ≤ D.card * m := by
    simpa using Finset.sum_le_card_nsmul D _ m hle
  have hσ' : ∑ a ∈ D, (a : ℤ) ≤ (D.card : ℤ) * m := by
    have := (Nat.cast_le (α := ℤ)).mpr hσ
    push_cast at this
    exact this
  have w645331 : 0 ≤ ∑ a ∈ D, (a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  have hd' : (d : ℤ) ≤ m := by exact_mod_cast hle d hd
  have w453312 : (D.card : ℤ) * d ≤ (D.card : ℤ) * m := by gcongr
  rw [abs_sub_le_iff]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℤ) D.card, Nat.cast_nonneg (α := ℤ) d]

private lemma w973397 (w807491 : w056118) {m e : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Finset.range (m + 1)) (hcard : D.card = e + 2) {x n : ℕ} (hx : 1 ≤ x)
    (w728137 : ∏ d ∈ D, (x + d) = n !) :
    ∃ y : ℤ, 2 ≤ y ∧ |((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2)| ≤
      (w634564 m (e + 2) : ℤ) * y ^ e := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((e + 2 : ℕ) : ℤ) * x + ∑ d ∈ D, (d : ℤ) := ⟨_, rfl⟩
  have w645331 : 0 ≤ ∑ d ∈ D, (d : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  have hy₂ : 2 ≤ y := by
    have hx' : (1 : ℤ) ≤ x := by exact_mod_cast hx
    rw [hy]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℤ) e]
  refine ⟨y, hy₂, ?_⟩
  have w800715 := w807491 D (fun d => ((e + 2 : ℕ) : ℤ) * d - ∑ d ∈ D, (d : ℤ)) y
  beta_reduce at w800715
  have w689457 : ∏ d ∈ D, (y + (((e + 2 : ℕ) : ℤ) * d - ∑ d ∈ D, (d : ℤ))) =
      ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) := by
    rw [hy, w157127, hcard, w728137]
  have hle : ∏ d ∈ D, (1 + |((e + 2 : ℕ) : ℤ) * d - ∑ d ∈ D, (d : ℤ)|) ≤
      (w634564 m (e + 2) : ℤ) := by
    calc _ ≤ ∏ _d ∈ D, (1 + ((e + 2 : ℕ) : ℤ) * m) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            fun d hd => by linarith [w762616 hD hcard hd]
      _ = _ := by rw [Finset.prod_const, hcard]; simp [w634564]
  rw [w689457, w552976 hcard, zero_mul, sub_zero, hcard, abs_of_pos (a := y) (by omega)] at w800715
  have h : y ^ 2 * |((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2)| ≤
      y ^ 2 * ((w634564 m (e + 2) : ℤ) * y ^ e) :=
    calc _ ≤ _ := w800715
      _ ≤ (w634564 m (e + 2) : ℤ) * y ^ (e + 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h (by positivity)

end w025231

open w025231 in
theorem w688727 : w025231 := by
  intro w487018 w807491 hgt K hK m k hk D hD hcard x n hx w728137
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  obtain ⟨y, hy, hr⟩ := w973397 w807491 hD hcard hx w728137
  have hA : 1 ≤ w255457 m (e + 2) (K (e + 2 - 1)) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold w255457 w634564; positivity)
  have hB : 1 ≤ w112405 (e + 2) := Nat.one_le_pow _ _ (by norm_num)
  have hc : ((e + 2 : ℕ) : ℤ) ^ (e + 2) ≠ 0 := by positivity
  unfold w559856
  by_cases hr₀ : ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2) = 0
  · have h := w487018 _ y (e + 2) n (by omega) hc (by linarith)
    have habs : (((e + 2 : ℕ) : ℤ) ^ (e + 2)).natAbs = (e + 2) ^ (e + 2) := by
      rw [← Nat.cast_pow]
      rfl
    rw [habs] at h
    exact le_of_lt (lt_of_lt_of_le h (Nat.le_add_left _ _))
  by_contra! hlt
  have w520164 : 4 * w255457 m (e + 2) (K (e + 2 - 1)) * w112405 (e + 2) ^ 2
      ≤ n := le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have w602823 := hgt _ _ n hA hB w520164
  obtain ⟨r, w350856⟩ : ∃ r : ℤ, r = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2) :=
    ⟨_, rfl⟩
  rw [← w350856] at hr hr₀
  have heq : y ^ (e + 2) + r = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) := by rw [w350856]; ring
  have w324516 := hK (e + 2) hk y r _ (e + 2) n (by omega) (by omega) hr₀ hc heq
  have w354342 : ((e + 2 - 1 : ℕ) : ℝ) + 1 = ((e + 2 : ℕ) : ℝ) := by
    rw [show e + 2 - 1 = e + 1 by omega]
    push_cast
    ring
  rw [w354342] at w324516
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have w834292 : |(y : ℝ)| = y := abs_of_pos (by linarith)
  have hcR : |((((e + 2 : ℕ) : ℤ) ^ (e + 2) : ℤ) : ℝ)| = ((e + 2 : ℕ) : ℝ) ^ (e + 2) := by
    push_cast
    exact abs_of_pos (by positivity)
  have w164261 : |((e + 2 : ℕ) : ℤ) ^ (e + 2)| * (n ! : ℤ) ≤ |y| ^ (e + 2) + |r| := by
    rw [← Nat.abs_cast (n !), ← abs_mul, ← heq, ← abs_pow]
    exact abs_add_le _ _
  have hn := w998234 (e := e) (n := n) (K := (K (e + 2 - 1) : ℝ))
    (S := (w634564 m (e + 2) : ℝ)) (Z := |(y : ℝ)|) (r := |(r : ℝ)|)
    (C := |((((e + 2 : ℕ) : ℤ) ^ (e + 2) : ℤ) : ℝ)|) (T := 4) (F := (n ! : ℝ))
    (by rw [w834292]; linarith) (by positivity) (abs_nonneg _) (by rw [w834292]; exact_mod_cast hr)
    (by exact_mod_cast Int.one_le_abs hc) (by norm_num) (by positivity) (by exact_mod_cast w164261)
    w324516
  have hAB : (n ! : ℝ) ≤ (w255457 m (e + 2) (K (e + 2 - 1)) : ℝ) *
      (w112405 (e + 2) : ℝ) ^ n := by
    calc (n ! : ℝ) ≤ _ := hn
      _ ≤ (1 + (w634564 m (e + 2) : ℝ)) * ((((K (e + 2 - 1) : ℕ) : ℝ) + 1) ^ (e + 2) *
            ((w634564 m (e + 2) : ℝ) *
              |((((e + 2 : ℕ) : ℤ) ^ (e + 2) : ℤ) : ℝ)|) ^ (e + 3)) ^ (e + 2) *
            ((4 : ℝ) ^ ((e + 3) * (e + 2))) ^ n := by
          gcongr
          linarith
      _ = _ := by
          rw [hcR]
          simp only [w255457, w112405]
          push_cast
          ring
  have hle : n ! ≤ w255457 m (e + 2) (K (e + 2 - 1)) *
      w112405 (e + 2) ^ n := by exact_mod_cast hAB
  exact absurd w602823 (not_lt.mpr hle)

end w439130.w409989.w451509
