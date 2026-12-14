module
public import P.M52396
public import P.M50059
public import P.M53020
public import P.M51851

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField IsDedekindDomain w439130.w203918

private theorem w298424 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    w698702 v (1 : L) = 0 := by
  simp [w698702]

private theorem w158571 {L ι : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
    (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    w698702 v (∏ i ∈ s, f i) = ∑ i ∈ s, w698702 v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w298424]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      w633397 L v _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem w978745 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) {z : L}
    (hz : z ≠ 0) (n : ℕ) : w698702 v (z ^ n) = n * w698702 v z := by
  induction n with
  | zero => simp [w298424]
  | succ n ih =>
    rw [pow_succ, w633397 L v _ _ (pow_ne_zero n hz) hz, ih]
    push_cast
    ring

private theorem w723261 {k : ℕ} (g : Fin (k + 2) → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), (g p.1 + g p.2) =
      ((k : ℤ) + 1) * ∑ a, g a := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ a b : Fin (k + 2), (if a < b then g a + g b else 0) =
      (if a < b then g a else 0) + (if a < b then g b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then g b else 0), ← Finset.sum_add_distrib]
  have w167635 : ∀ a : Fin (k + 2), ∑ b, ((if a < b then g a else 0) + (if b < a then g a else 0)) =
      ((k : ℤ) + 1) * g a := by
    intro a
    have h1 : ∀ b : Fin (k + 2), (if a < b then g a else 0) + (if b < a then g a else 0) =
        if b ≠ a then g a else 0 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, ne_of_gt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_lt h, not_lt_of_gt h]
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, w167635]

private theorem w250896 {N r n : ℕ} (hr : 0 < r) (h : N ∣ r * n) : N / Nat.gcd N r ∣ n := by
  have hg : 0 < Nat.gcd N r := Nat.gcd_pos_of_pos_right N hr
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  refine hcop.dvd_of_dvd_mul_left ?_
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right N r), ← mul_assoc, mul_comm (Nat.gcd N r),
    Nat.div_mul_cancel (Nat.gcd_dvd_left N r), hc]

private theorem w730647 (k : ℕ) :
    2 * ((k + 2).choose 2 : ℤ) = (k + 2) * (k + 1) ∧
      ((k + 3).choose 2 : ℤ) = (k + 2).choose 2 + (k + 2) := by
  have h1 : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, mul_add, ih]
      ring
  have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ' (k + 2) 1
  rw [Nat.choose_one_right] at h2
  constructor
  · have := h1 (k + 1)
    have h3 : ((2 * (k + 2).choose 2 : ℕ) : ℤ) = ((k + 2) * (k + 1) : ℕ) := by exact_mod_cast this
    push_cast at h3
    exact h3
  · rw [h2]
    push_cast
    ring

theorem w222285 : w000749 := by
  intro L _ _ N k ρ x x₀ z v hnorm hx hx₀ hz w373821 w864570 w562577 m hm
  have hinj : Function.Injective (v852754 ρ) := hnorm.2
  have hd : ∀ a, x - v852754 ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)
  have hd₀ : ∀ a, x₀ - v852754 ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
  have w220838 : ∀ a b, a ≠ b → w698702 v (v852754 ρ a - v852754 ρ b) = 0 := by
    intro a b hab
    by_contra h
    exact w373821 ⟨a, b, hab, h⟩
  have w145461 : ∀ a, w698702 v (x₀ - v852754 ρ a) = 0 := by
    intro a
    by_contra h
    exact w864570 ⟨a, h⟩
  obtain ⟨a₁, ha₁⟩ := w562577
  set o : Fin (k + 2) → ℤ := fun a => w698702 v (x - v852754 ρ a) with ho
  have w159613 : ∀ a b, a ≠ b → min (o a) (o b) ≤ 0 ∧ (o a ≠ o b → min (o a) (o b) = 0) := by
    intro a b hab
    have hsub : (x - v852754 ρ a) - (x - v852754 ρ b) = v852754 ρ b - v852754 ρ a := by ring
    have w713276 : x - v852754 ρ a ≠ x - v852754 ρ b := fun h => hab (hinj (by linear_combination -h))
    have h := w293917 L v _ _ (hd a) (hd b) w713276
    rw [hsub, w220838 b a hab.symm] at h
    exact ⟨h.1, fun h' => (h.2 h').symm⟩
  have w286148 : ∀ a b, a ≠ b → (x - v852754 ρ a)⁻¹ - (x - v852754 ρ b)⁻¹ ≠ 0 ∧
      w698702 v ((x - v852754 ρ a)⁻¹ - (x - v852754 ρ b)⁻¹) = -(o a + o b) := by
    intro a b hab
    have hab' : v852754 ρ a - v852754 ρ b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
    have heq : (x - v852754 ρ a)⁻¹ - (x - v852754 ρ b)⁻¹ =
        (v852754 ρ a - v852754 ρ b) * ((x - v852754 ρ a)⁻¹ * (x - v852754 ρ b)⁻¹) := by
      field_simp [hd a, hd b]
      ring
    have hi : (x - v852754 ρ a)⁻¹ * (x - v852754 ρ b)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hd a)) (inv_ne_zero (hd b))
    rw [heq]
    refine ⟨mul_ne_zero hab' hi, ?_⟩
    rw [w633397 L v _ _ hab' hi, w633397 L v _ _ (inv_ne_zero (hd a)) (inv_ne_zero (hd b)),
      w249218 L v, w249218 L v, w220838 a b hab]
    ring
  have hQ : w698702 v (w452056 ρ x) = -((k + 2 : ℤ) * ∑ a, o a) := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin (k + 2))), (x - v852754 ρ a)⁻¹ ≠ 0 :=
      fun a _ => inv_ne_zero (hd a)
    have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (x - v852754 ρ p.1)⁻¹ - (x - v852754 ρ p.2)⁻¹ ≠ 0 :=
      fun p hp => (w286148 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).1
    have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        w698702 v ((x - v852754 ρ p.1)⁻¹ - (x - v852754 ρ p.2)⁻¹) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), -(o p.1 + o p.2) :=
      Finset.sum_congr rfl fun p hp => (w286148 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).2
    unfold w452056
    rw [w633397 L v _ _ (Finset.prod_ne_zero_iff.mpr h1) (Finset.prod_ne_zero_iff.mpr h2),
      w158571 v _ _ h1, w158571 v _ _ h2, h3]
    simp only [w249218 L v, Finset.sum_neg_distrib]
    rw [w723261 o]
    ring
  have hS : (N : ℤ) ∣ ∑ a, o a := by
    have hf₀ : w698702 v (w941099 ρ x₀) = 0 := by
      unfold w941099
      rw [w158571 v _ _ fun a _ => hd₀ a]
      simp [w145461]
    have hf : w698702 v (w941099 ρ x) = ∑ a, o a := by
      unfold w941099
      rw [w158571 v _ _ fun a _ => hd a]
    have w830813 : z ^ N ≠ 0 := left_ne_zero_of_mul (hz ▸ hx)
    rw [← hf, ← hz, w633397 L v _ _ w830813 hx₀, hf₀, add_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [w298424]
    · rw [w978745 v (fun h => w830813 (by rw [h, zero_pow hN.ne'])) N]
      exact Dvd.intro _ rfl
  obtain ⟨w009678, hE⟩ := w730647 k
  have hc0 : (0 : ℤ) ≤ ((k + 2).choose 2 : ℕ) := by positivity
  have hm' : ∀ a, m ≤ -o a := fun a => (hm a).trans_eq (w249218 L v _)
  rw [hQ, Nat.cast_mul, hE]
  set μ := N / Nat.gcd N (k + 2) with hμ
  set c : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  by_cases hneg : ∃ a₂, o a₂ < 0
  ·
    obtain ⟨a₂, ha₂⟩ := hneg
    have w264725 : ∀ b, o b = o a₂ := by
      intro b
      by_cases hb : b = a₂
      · rw [hb]
      · by_contra w713276
        have h := (w159613 b a₂ hb).2 w713276
        have : min (o b) (o a₂) ≤ o a₂ := min_le_right _ _
        omega
    have hsum : ∑ a, o a = (k + 2) * o a₂ := by
      rw [Finset.sum_congr rfl fun b _ => w264725 b, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsum] at hS ⊢
    have hdvd : N ∣ (k + 2) * (o a₂).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hS
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hμt : μ ≤ (o a₂).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂.ne) (w250896 (by omega) hdvd)
    have w693231 : (μ : ℤ) ≤ -o a₂ := by omega
    have h1 : (μ : ℤ) * c ≤ -o a₂ * c := mul_le_mul_of_nonneg_right w693231 hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₂ :=
      mul_le_mul_of_nonneg_left (hm' a₂) (by positivity)
    nlinarith
  ·
    push Not at hneg
    have hu : 0 < o a₁ := lt_of_le_of_ne (hneg a₁) (Ne.symm ha₁)
    have w258893 : ∀ b, b ≠ a₁ → o b = 0 := by
      intro b hb
      have h := (w159613 b a₁ hb).1
      have := hneg b
      omega
    have hsum : ∑ a, o a = o a₁ :=
      Finset.sum_eq_single a₁ (fun b _ hb => w258893 b hb) (fun h => absurd (Finset.mem_univ a₁) h)
    rw [hsum] at hS ⊢
    have w069185 : (μ : ℤ) ≤ o a₁ := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hμ, hN]
        omega
      · have w070485 : (N : ℤ) ≤ o a₁ := Int.le_of_dvd hu hS
        have : μ ≤ N := Nat.div_le_self _ _
        omega
    have h1 : (μ : ℤ) * c ≤ o a₁ * c := mul_le_mul_of_nonneg_right w069185 hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₁ :=
      mul_le_mul_of_nonneg_left (hm' a₁) (by positivity)
    nlinarith

end w439130.w642147
