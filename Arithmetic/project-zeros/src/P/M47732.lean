module
public import P.M34784
public import P.M31606
public import P.M44890
public import P.M94009
public import P.M49854
public import P.M60501
public import P.M49100
public import P.M79288
public import P.M19731

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w891121

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098 w920300.v468098.v811615 w920300.v468098.w784141

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem w746426 {P : w189047} {m : ℕ} {a b a' b' : ℤ} (hP : P.v364617 m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.v364617 m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem w656752 {P : w189047} {m : ℕ} {a b a' b' : ℤ} (hP : P.v364617 m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.v364617 m a' b' :=
  w746426 hP fun j k w713276 => ⟨ha.trans (hP.2.2.2 j k w713276).1, lt_of_lt_of_le (hP.2.2.2 j k w713276).2 hb⟩

theorem w974226 (hη : 0 < η) : w771498.w355499 η ≤ w517947 η := by
  unfold w771498.w355499 w517947
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem w821721 (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < w771498.w355499 η := by
  have w461017 : (8 / 5 : ℝ) < 1.8 := by norm_num
  have w643135 : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 w643135
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold w771498.w355499
  exact Int.lt_ceil.2 h4

theorem w951046 (hη : 0 < η) {k : ℤ} (hk : v599355.w864605 η k) : 0 ≤ k ∧ k < w771498.w355499 η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, w821721 hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have w532320 : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast w532320.le

theorem w951217 (hN : v037641 h η β r k₀) {k : ℤ} (hk : w185362 h η β k) : 0 ≤ k ∧ k < w771498.w355499 η := by
  refine ⟨(w597998.w849958 hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.w890138
  have hβ' := hN.w496059
  have h2 := hk.2
  unfold w841399 w716089 at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact w821721 hη (le_of_mul_le_mul_left e1 hh)

theorem w238447 (hh : 0 < h) {ω : w189047} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : w809602 h η β r ω l j k = 0 := by
  have hμ : 0 < w716089 h η k := mul_pos hh (Real.exp_pos _)
  unfold w809602 w982898 w614566
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem w839666 (i j : ℕ) (k : ℤ) : v599355.v407895 r i j k ≤ 1 := by
  unfold v599355.v407895
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem w564344 {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end w920300.v468098.w167928.w891121

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.v811615 w920300.v468098.w784141

open Classical

variable {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem w615781 (hN : v037641 h η β r k₀)
    (hc : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (w914655 α).v364617 r 0 (w771498.w355499 η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.w879364; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · have hs := hc.w575426 α j k
    have h0 : (0 : ℝ) ≤ w914655 α (j + 1) k := (w914655 α (j + 1) k).2
    have : ((w914655 α (j + 1) k : ℝ)) ≤ w914655 α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.w153901 α j k).trans (w318257.w751303 r η k₀ α.2 j k)
  · exact le_antisymm ((hc.w153901 α j k).trans_eq ((w597998.w872220 hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : v599355.w864605 η k
    · exact w891121.w951046 hN.w890138 hb
    · exact absurd (hc.w695988 α j k hb) w713276

theorem w904235 (hN : v037641 h η β r k₀) (hω : ∀ α, (w914655 α).v364617 r 0 (w771498.w355499 η)) (x : w386538 Φ β r) :
    (w459410 (β := β) h η w914655 x).v364617 r 0 (w771498.w355499 η) := by
  have w112801 := w374184 hN (w891121.w656752 (hω x.1) hN.w721048 (w891121.w974226 hN.w890138)) (Fin.is_le x.2)
  refine w891121.w746426 w112801 fun j k w713276 => ?_
  by_cases h0 : w914655 x.1 j k = 0
  · exact absurd (w891121.w238447 hN.h_pos h0) w713276
  · exact (hω x.1).2.2.2 j k h0

theorem w510600 {σ : Type} {P : σ → w189047} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).v364617 m k₁ k₂)
    (x : σ) : (w391350 θ P x).v364617 m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => w713276 ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem w437411 (hN : v037641 h η β r k₀) (x : w386538 Φ β r) :
    (w934859 (Φ := Φ) (β := β) (r := r) h η x).v364617 r 0 (w771498.w355499 η) := by
  have w112801 := w090261 (Φ := Φ) hN.h_pos hN.w890138 hN.w751549 hN.w496059 hN.w879364 hN.w721048 x
  refine w891121.w746426 w112801 fun j k w713276 => ?_
  by_cases hI : w185362 h η β k
  · exact w891121.w951217 hN hI
  · exact absurd (show w934859 (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold w934859 w719490
      rw [if_neg hI]) w713276

theorem w265915 (hN : v037641 h η β r k₀) : 1 / 2 ≤ w536569 β r ∧ w536569 β r ≤ 1 := by
  have hβ := hN.w751549
  have hβ' := hN.w496059
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hW : 60 * (r : ℝ) / β ≤ w021946 β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ w021946 β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by
    unfold w288658
    push_cast
    ring
  have w547309 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w083854 : (0 : ℝ) < 3 * w288658 β r := by
    rw [hρ]
    linarith
  unfold w536569
  constructor
  · rw [le_div_iff₀ w083854, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' w547309]
  · rw [div_le_one w083854, hρ]
    nlinarith [mul_nonneg hβ.le w547309]

theorem w038347 (hN : v037641 h η β r k₀) (w914655 : Φ × Fin (r + 1) → w189047) :
    ∑ x : w386538 Φ β r, w189047.wt (w459410 (β := β) h η w914655 x) η r 0 (w771498.w355499 η) =
      (∑ l, (w398373 β r l : ℝ)) * ∑ α, w189047.wt (w914655 α) η r 0 (w771498.w355499 η) := by
  unfold w189047.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [w459410]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, w260995 hN, ← Finset.sum_mul, mul_assoc]

theorem w852537 (hN : v037641 h η β r k₀)
    (hc : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e) (x : w386538 Φ β r) (j : ℕ) (k : ℤ) :
    w459410 (β := β) h η w914655 x j k - (w536569 β r).toNNReal = w934859 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ w536569 β r := le_trans (by norm_num) (w265915 hN).1
  have e := (w410333 hN (ω := w914655 x.1) (i := x.1.2)
    (fun j k => (hc.w153901 x.1 j k).trans (w318257.w751303 r η k₀ x.1.2 j k))
    (fun j k hk => hc.w596659 x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [w891121.w564344 hθ] at e
  exact e

theorem w220506 (hN : v037641 h η β r k₀) (x : w386538 Φ β r) (j : ℕ) (k : ℤ) :
    w053920 (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (w536569 β r).toNNReal =
      w934859 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ w536569 β r := le_trans (by norm_num) (w265915 hN).1
  have e := (w410333 hN (ω := v599355.v407895 r x.1.2) (i := x.1.2) (fun j k => w891121.w839666 _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [w891121.w564344 hθ] at e
  exact e

theorem w556499 (hN : v037641 h η β r k₀)
    (hc : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : w386538 Φ β r, w189047.wt (w391350 (w536569 β r).toNNReal (w459410 (β := β) h η w914655) x) η r 0 (w771498.w355499 η) +
        ∑ x : w386538 Φ β r, w189047.wt (w934859 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (w771498.w355499 η) =
      ∑ x : w386538 Φ β r, w189047.wt (w459410 (β := β) h η w914655 x) η r 0 (w771498.w355499 η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold w189047.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← w852537 hN hc x j k]
  congr 1
  have : min (w459410 (β := β) h η w914655 x j k) (w536569 β r).toNNReal +
      (w459410 (β := β) h η w914655 x j k - (w536569 β r).toNNReal) = w459410 (β := β) h η w914655 x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem w371674 (hN : v037641 h η β r k₀)
    (hc : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    w189047.wt (w914655 α) η r 0 (w771498.w355499 η) = w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold w189047.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (w771498.w355499 η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.w890138.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : w914655 α j k = 0 := by
    by_contra w713276
    have := (w615781 hN hc α).2.2.2 j k w713276
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem w574082 {P : w189047} {m : ℕ} (hη : 0 < η) (w018422 : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ w189047.wt P η m 0 (w771498.w355499 η) ∧ w189047.wt P η m 0 (w771498.w355499 η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact v599355.w513008.w078909 P hP hη (le_of_le_of_eq w018422 (by norm_num)) m

theorem w809944 (hN : v037641 h η β r k₀) : ∑ l, (w398373 β r l : ℝ) ≤ w021946 β r + 1 := by
  have h1 : ∀ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (w021946 β r - l + r : ℕ) ≤ w288658 β r := by
      unfold w288658
      omega
    have hle' : ((w021946 β r - l + r : ℕ) : ℝ≥0) ≤ (w288658 β r : ℝ≥0) := by exact_mod_cast hle
    have hw : w398373 β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (w398373 β r l : ℝ) ≤ ∑ _l : Fin (w021946 β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = w021946 β r + 1 := by simp

theorem w742409 {h₀ : ℕ} (hN : v037641 h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (w021946 β r + 1))
    (lv : Fin (2 ^ h₀)) :
    w079898 h₀ (w934859 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      w189047.w225257 (fun k => w881689 η β r h₀ (l, lv) k - i) := by
  exact w743571.w193249 hN φ i l lv

end w920300.v468098.w167928
