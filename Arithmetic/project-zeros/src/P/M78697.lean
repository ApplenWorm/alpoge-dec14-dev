module

public import P.M29847

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w151172 [NeZero k] (c : Fin k) (n : ℕ) : F.v111767 c n = c + Fin.ofNat k n := by
  apply Fin.ext
  simp only [w831772.v111767, Fin.val_add, Fin.val_ofNat]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  conv_lhs => rw [Nat.add_comm, Nat.add_mod]

theorem w053651 (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ ∑ j ∈ Finset.range P.card, (1 : ℝ) / (j + 1) := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | w713276
    · simp
    · set p := P.max' w713276 with hp
      have hpP : p ∈ P := P.max'_mem w713276
      have hcard : P.card ≤ p := by
        have hsub : P ⊆ Finset.Icc 1 p := fun q hq =>
          Finset.mem_Icc.2 ⟨hP q hq, P.le_max' q hq⟩
        simpa using Finset.card_le_card hsub
      have hlt : P.erase p ⊂ P := Finset.erase_ssubset hpP
      have h1 := ih (P.erase p) hlt fun q hq => hP q (Finset.mem_of_mem_erase hq)
      rw [← Finset.add_sum_erase P _ hpP, Finset.card_erase_of_mem hpP] at *
      have hc : 1 ≤ P.card := Finset.card_pos.2 w713276
      have hsplit : ∑ j ∈ Finset.range P.card, (1 : ℝ) / (j + 1) =
          ∑ j ∈ Finset.range (P.card - 1), (1 : ℝ) / (j + 1) + 1 / ((P.card - 1 : ℕ) + 1) := by
        conv_lhs => rw [show P.card = P.card - 1 + 1 by omega]
        rw [Finset.sum_range_succ]
      rw [hsplit]
      have hp1 : (1 : ℝ) / p ≤ 1 / ((P.card - 1 : ℕ) + 1) := by
        have : ((P.card - 1 : ℕ) : ℝ) + 1 ≤ p := by
          have : P.card - 1 + 1 ≤ p := by omega
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by positivity) this
      linarith

theorem w050790 (n : ℕ) (w : Fin k) : (Finset.univ.filter fun c => F.v111767 c n = w).card = 1 := by
  haveI : NeZero k := ⟨by have := F.two_le; omega⟩
  simp_rw [F.w151172, ← eq_sub_iff_add_eq]
  simp [Finset.filter_eq']


theorem w374220 (c : Fin k) (n : ℕ) (w : Fin k) :
    (n : ℝ) / k - 1 ≤ ((Finset.range n).filter fun m => F.v111767 c m = w).card := by
  haveI : NeZero k := ⟨by have := F.two_le; omega⟩
  have hk : 0 < k := by have := F.two_le; omega
  set r : ℕ := ((w - c : Fin k) : ℕ) with hr
  have hrk : r < k := (w - c).isLt
  have hinj : Function.Injective fun t : ℕ => t * k + r := fun t₁ t₂ h => by
    simp only at h
    have := Nat.eq_of_mul_eq_mul_right hk (by omega : t₁ * k = t₂ * k)
    exact this
  have hsub : (Finset.range (n / k)).map ⟨fun t => t * k + r, hinj⟩ ⊆
      (Finset.range n).filter fun m => F.v111767 c m = w := by
    intro m hm
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hm
    obtain ⟨t, ht, rfl⟩ := hm
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have h1 : (t + 1) * k ≤ n / k * k := Nat.mul_le_mul_right k ht
      have h2 : n / k * k ≤ n := Nat.div_mul_le_self n k
      nlinarith
    · rw [F.w151172, add_comm, ← eq_sub_iff_add_eq]
      apply Fin.ext
      rw [Fin.val_ofNat]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hrk, hr, Nat.mod_eq_of_lt (w - c).isLt]
  have hcard : n / k ≤ ((Finset.range n).filter fun m => F.v111767 c m = w).card := by
    simpa using Finset.card_le_card hsub
  have w942730 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlt : (n : ℝ) < ((n / k : ℕ) + 1 : ℝ) * k := by
    have : n < (n / k + 1) * k := by
      have := Nat.lt_div_mul_add (a := n) hk
      linarith
    exact_mod_cast this
  have w157548 : (n : ℝ) / k - 1 < (n / k : ℕ) := by
    rw [div_sub_one w942730.ne', div_lt_iff₀ w942730]
    linarith
  have : ((n / k : ℕ) : ℝ) ≤ ((Finset.range n).filter fun m => F.v111767 c m = w).card := by exact_mod_cast hcard
  linarith


theorem w044668 (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter fun m => F.v111767 c m = F.v111767 c n).card = n / k := by
  haveI : NeZero k := ⟨by have := F.two_le; omega⟩
  have hk : 0 < k := by have := F.two_le; omega
  have hiff : ∀ m, F.v111767 c m = F.v111767 c n ↔ m % k = n % k := by
    intro m
    rw [F.w151172, F.w151172, add_right_inj, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat]
  simp_rw [hiff]
  have hinj : Function.Injective fun t : ℕ => t * k + n % k := fun t₁ t₂ h => by
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right hk (by omega)
  have heq : (Finset.range n).filter (fun m => m % k = n % k) =
      (Finset.range (n / k)).map ⟨fun t => t * k + n % k, hinj⟩ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm, w245098⟩
      refine ⟨m / k, ?_, ?_⟩
      · have e1 := Nat.div_add_mod m k
        have e2 := Nat.div_add_mod n k
        have : k * (m / k) < k * (n / k) := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      · have e1 := Nat.div_add_mod m k
        rw [← w245098]
        linarith [Nat.mul_comm k (m / k)]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : (t + 1) * k ≤ n / k * k := Nat.mul_le_mul_right k ht
        have e2 := Nat.div_add_mod n k
        have : n % k < k := Nat.mod_lt n hk
        nlinarith
      · simp [Nat.add_mod]
  rw [heq, Finset.card_map, Finset.card_range]


theorem w873962 (v : Fin k) :
    ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| ≤ 2 * Real.log (Real.exp 1 * k) := by
  have hk : 1 ≤ k := by have := F.two_le; omega
  set P : Finset ℕ := ((Finset.univ.erase v).filter fun w => 0 < F.node w - F.node v).image
    fun w => (F.node w - F.node v).toNat with hP
  set Q : Finset ℕ := ((Finset.univ.erase v).filter fun w => ¬ 0 < F.node w - F.node v).image
    fun w => (F.node v - F.node w).toNat with hQ
  have w713276 : ∀ w ∈ Finset.univ.erase v, F.node w - F.node v ≠ 0 := fun w hw h =>
    Finset.ne_of_mem_erase hw (F.inj (by omega))
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v) (fun w => 0 < F.node w - F.node v)
    (fun w => 1 / |((F.node w - F.node v : ℤ) : ℝ)|)
  have hPs : ∑ w ∈ (Finset.univ.erase v).filter (fun w => 0 < F.node w - F.node v),
      1 / |((F.node w - F.node v : ℤ) : ℝ)| = ∑ p ∈ P, (1 : ℝ) / p := by
    rw [hP, Finset.sum_image]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have h := (Finset.mem_filter.1 hw).2
      congr 1
      rw [abs_of_pos (by exact_mod_cast h)]
      have : ((F.node w - F.node v).toNat : ℤ) = F.node w - F.node v := Int.toNat_of_nonneg h.le
      exact_mod_cast this.symm
    · intro w₁ h₁ w₂ h₂ h
      have a₁ := (Finset.mem_filter.1 h₁).2
      have a₂ := (Finset.mem_filter.1 h₂).2
      simp only at h
      exact F.inj (by omega)
  have hQs : ∑ w ∈ (Finset.univ.erase v).filter (fun w => ¬ 0 < F.node w - F.node v),
      1 / |((F.node w - F.node v : ℤ) : ℝ)| = ∑ p ∈ Q, (1 : ℝ) / p := by
    rw [hQ, Finset.sum_image]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have h := (Finset.mem_filter.1 hw).2
      have hw' := w713276 w (Finset.mem_filter.1 hw).1
      have hneg : F.node w - F.node v < 0 := by omega
      congr 1
      rw [abs_of_neg (by exact_mod_cast hneg)]
      have : ((F.node v - F.node w).toNat : ℤ) = F.node v - F.node w := Int.toNat_of_nonneg (by omega)
      push_cast
      have := congrArg (fun x : ℤ => (x : ℝ)) this
      push_cast at this
      linarith
    · intro w₁ h₁ w₂ h₂ h
      have a₁ := (Finset.mem_filter.1 h₁).2
      have a₂ := (Finset.mem_filter.1 h₂).2
      have b₁ := w713276 w₁ (Finset.mem_filter.1 h₁).1
      have b₂ := w713276 w₂ (Finset.mem_filter.1 h₂).1
      simp only at h
      exact F.inj (by omega)
  have hP1 : ∀ p ∈ P, 1 ≤ p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    have := (Finset.mem_filter.1 hw).2
    omega
  have w146387 : ∀ p ∈ Q, 1 ≤ p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    have h := (Finset.mem_filter.1 hw).2
    have hw' := w713276 w (Finset.mem_filter.1 hw).1
    omega
  have hPc : P.card ≤ k := le_trans Finset.card_image_le
    (le_trans (Finset.card_filter_le _ _) (by simp))
  have w894379 : Q.card ≤ k := le_trans Finset.card_image_le
    (le_trans (Finset.card_filter_le _ _) (by simp))
  have hH : ∀ m ≤ k, ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) ≤ 1 + Real.log k := by
    intro m hm
    have h1 : ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun j _ _ => by positivity
    have h2 := harmonic_le_one_add_log k
    have h3 : (harmonic k : ℝ) = ∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1) := by
      simp [harmonic]
    linarith
  have w463900 : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  rw [← hsplit, hPs, hQs, w463900]
  have := w053651 P hP1
  have := w053651 Q w146387
  linarith [hH P.card hPc, hH Q.card w894379]


theorem w128152 {a : ℕ} (ha : 1 ≤ a) {w v : Fin k} (h : w ≠ v) :
    Real.log |((F.u a w v : ℤ) : ℝ)| ≤ Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.node w - F.node v ≠ 0 := fun h0 => h (F.inj (by omega))
  have hD1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hu : ((F.u a w v : ℤ) : ℝ) = a * ((F.node w - F.node v : ℤ) : ℝ) + 1 := by
    simp [w831772.u]
  have hpos : 0 < (a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)| := mul_pos (by linarith) (by linarith)
  have habs : |((F.u a w v : ℤ) : ℝ)| ≤ a * |((F.node w - F.node v : ℤ) : ℝ)| + 1 := by
    rw [hu]
    calc |(a : ℝ) * ((F.node w - F.node v : ℤ) : ℝ) + 1|
        ≤ |(a : ℝ) * ((F.node w - F.node v : ℤ) : ℝ)| + |(1 : ℝ)| := abs_add_le _ _
      _ = a * |((F.node w - F.node v : ℤ) : ℝ)| + 1 := by
        rw [abs_mul, abs_one, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a)]
  have w727569 : 0 ≤ Real.log |((F.node w - F.node v : ℤ) : ℝ)| := Real.log_nonneg hD1
  have w064753 : 0 ≤ Real.log a := Real.log_nonneg ha'
  have w715598 : 0 < 1 / |((F.node w - F.node v : ℤ) : ℝ)| := by
    have : (0 : ℝ) < |((F.node w - F.node v : ℤ) : ℝ)| := by linarith
    positivity
  rcases eq_or_lt_of_le (abs_nonneg ((F.u a w v : ℤ) : ℝ)) with h0 | h0
  · rw [← h0, Real.log_zero]
    linarith
  · have h1 := Real.log_le_log h0 habs
    have hx : (0 : ℝ) < 1 + 1 / ((a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)|) := by positivity
    have e : (a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)| + 1 =
        (a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)| * (1 + 1 / ((a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)|)) := by
      field_simp
    have h2 : Real.log ((a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)| *
        (1 + 1 / ((a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)|))) =
        Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          Real.log (1 + 1 / ((a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)|)) := by
      rw [Real.log_mul hpos.ne' hx.ne', Real.log_mul (by linarith : (a : ℝ) ≠ 0) (by linarith)]
    have h3 := Real.log_le_sub_one_of_pos hx
    have h4 : 1 / ((a : ℝ) * |((F.node w - F.node v : ℤ) : ℝ)|) ≤ 1 / |((F.node w - F.node v : ℤ) : ℝ)| :=
      one_div_le_one_div_of_le (by linarith) (by nlinarith)
    rw [e, h2] at h1
    linarith


end w831772

end w920300.w403676
