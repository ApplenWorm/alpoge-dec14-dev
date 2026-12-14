module
public import P.M71579

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743.w578811
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.w665743

def w452226 (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem w500616 {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    w452226 N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem w149791 {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    w323308 r (fun α : Fin N × Fin M' => g α.1) (w452226 N r M' (Sum.inl a)) =
      w189047.w225257 fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [w500616]
  unfold w323308 w928885
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem w585253 {N r M' : ℕ} (e₀ w056248 : ℕ) (a : Fin N × Fin r × Fin M') :
    w674901 r (w300169 e₀ w056248) (w452226 N r M' (Sum.inl a)) = 2 ^ w056248 := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [w500616]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else w056248) = 2 ^ w056248
  simp [h1]

theorem w875955 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (w054873 : w875043 η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (w323308 m f α).v364617 m 0 (w355499 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold w189047.v364617 w323308 w928885 w189047.w225257
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' w610183
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt w610183 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have w715245 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k w713276
    dsimp only at w713276
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at w713276
    have w029106 : f α.1 k ≠ 0 := by omega
    obtain ⟨w532320, w354342⟩ := w054873 α.1 k w029106
    refine ⟨w532320, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) w354342
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold w355499
    exact Int.lt_ceil.mpr (by linarith)

theorem w436750 {η : ℝ} (hη : 0 < η) : 0 ≤ w355499 η := by
  unfold w355499
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem w763274 {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 100) : (w355499 η : ℝ) * η ≤ 1 := by
  unfold w355499
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem w853266 {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    w189047.wt (w323308 m f α) η m 0 (w355499 η) ≤ 3 * m := by
  have hd : ∀ k, w928885 m f α k ≤ m := fun k => by
    unfold w928885
    have := hf α.1 k
    have := α.2.isLt
    omega
  have w547309 := w436750 hη
  have w500062 := w763274 hη w387727
  have hc : (((w355499 η).toNat : ℕ) : ℝ) = (w355499 η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg w547309
  have hsum := w102973.w186403 η (w355499 η).toNat
  rw [Int.toNat_of_nonneg w547309, hc] at hsum
  have he : Real.exp ((w355499 η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr w500062).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold w323308
  rw [w102973.w956584 _ η m 0 (w355499 η) hd]
  calc ∑ k ∈ Finset.Ico 0 (w355499 η), (w928885 m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (w355499 η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (w102973.w017880 hη.le k)
    _ = m * (Real.exp ((w355499 η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem w106499 {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (w387727 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    w330231 h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold w330231
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w262360 : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) w667311) (hL 0)
  have w220495 : ∀ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := w853266 hη w387727 f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w667311
    calc w189047.wt (w323308 m f α) η m 0 (w355499 η) * e α.2 * Real.log 2
        = w189047.wt (w323308 m f α) η m 0 (w355499 η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => w220495 α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end w920300.w665743.w578811
