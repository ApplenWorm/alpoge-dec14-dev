module

public import P.M17872
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace w632245

variable {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem w133192 (α : σ) (j : ℕ) (c : ℤ) :
    w716736 A f α j c = if j < f α c then A else 0 := by
  simp only [w716736, w773381, w189047.w225257]
  split_ifs <;> simp

theorem w297013 (π : Pl) (j : ℕ) (c : ℤ) :
    w352927 e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - w561867.v054334 h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [w352927, w561867.w203862]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [w133192]
  split_ifs <;> simp_all

theorem w886485 (π : Pl) (j : ℕ) (c : ℤ) :
    w352927 e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then w561867.v054334 h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [w352927, w561867.w203862]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [w133192]
  split_ifs <;> simp_all

theorem w385695 (ι : w776805) (j : ℕ) (c : ℤ) :
    w352927 e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [w352927, w561867.w203862, Equiv.symm_apply_apply]
  exact w133192 _ _ _

theorem w057363 (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.w904357
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [w133192, if_pos hc]
  exact hA

theorem w983049 (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (w561867.v054334 h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have hh : 0 < h := lt_of_lt_of_le ht hH.w318159
  have w605702 : 0 < lam := by linarith [hH.w571296]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have w354342 : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.w890138.le)) hH.ratio
  unfold w561867.v054334
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right w605702]
  nlinarith

theorem w130351 (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (w561867.v054334 h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have hh : 0 < h := lt_of_lt_of_le ht hH.w318159
  have w605702 : 0 < lam := by linarith [hH.w571296]
  have h1 := w983049 hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ w605702]
    linarith [hH.w571296]
  linarith

theorem w689470 (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    w561867.v054334 h η lam c ≤ A ∧ w561867.v054334 h η lam c ≤ 1 := by
  have h1 := w130351 hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.w904357
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem w358570 (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : w561867.v054334 h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.w162176
  have hh : 0 < h := lt_of_lt_of_le ht hH.w318159
  have w605702 : 0 < lam := by linarith [hH.w571296]
  have h1 := w983049 hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right w605702]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end w632245

theorem w904072 {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (w352927 e h η lam A f α).v364617 m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.w349825
  have w346887 : A ≠ 0 := by
    intro h0
    have := hH.w904357
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (w352927 e h η lam A f (e.up π)).v364617 m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c w713276 => ?_⟩
      · rw [w632245.w297013, w632245.w297013]
        have := hH.w284285 π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [w632245.w297013]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [w632245.w297013]
        have h1 := hH.w079639 (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [w632245.w297013] at w713276
        split_ifs at w713276 with h1 h2
        · exact w632245.w057363 hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [w632245.w133192, if_pos h2]; exact w346887)
        · exact absurd rfl w713276
    · show (w352927 e h η lam A f (e.lo π)).v364617 m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c w713276 => ?_⟩
      · rw [w632245.w886485, w632245.w886485]
        have := hH.w284285 π c
        have hφA : f (e.lo π) c < f (e.up π) c → w561867.v054334 h η lam c ≤ A :=
          fun hc => (w632245.w689470 hH (w632245.w057363 hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [w632245.w886485]
        split_ifs with h1
        · exact (w632245.w689470 hH (w632245.w057363 hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [w632245.w886485]
        have h1 := hH.w079639 (e.up π) c
        have h2 := (hH.w284285 π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [w632245.w886485] at w713276
        split_ifs at w713276 with h1 h2
        · exact w632245.w057363 hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [w632245.w133192, if_pos h2]; exact w346887)
        · exact absurd rfl w713276
  · have w759487 : w352927 e h η lam A f (e (Sum.inr ι)) = w716736 A f (e (Sum.inr ι)) := by
      funext j c
      rw [w632245.w385695, w632245.w133192]
    rw [w759487]
    exact hH.ok _

theorem w653861 {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : w561867 Pl w776805 σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    w391350 (A - 2 * θ) (w161837 θ (w352927 e h η lam A f)) = w716736 (A - 2 * θ) f := by
  have w258792 : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left w258792 A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [w391350, w161837]
  rw [w632245.w133192]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (w352927 e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [w632245.w297013]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := w632245.w358570 hH (w632245.w057363 hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : w561867.v054334 h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (w352927 e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [w632245.w886485]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := w632245.w358570 hH (w632245.w057363 hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [w632245.w385695]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end w920300.w502244

