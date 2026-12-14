import P.M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w784839
variable {A : v166225}

theorem w637982 {s : A.v129527} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    w168457 (w904492.w781849 (s, (Q : A.v129527)) (j + 1) () i) ≤ j * Real.log Q := by
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have w682728 : house ((Q : A.v129527) : A.F) = Q := by
    rw [show ((Q : A.v129527) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((w904492.w781849 (s, (Q : A.v129527)) (j + 1) () i : A.v129527) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [w904492.w781849, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.v129527) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.v129527) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [w682728, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [w168457, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ w146387) key)

theorem w395745 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.v129527) (b : Matrix κ ι A.v129527) :
    v341367 (a * b) = v341367 a * v341367 b :=
  Matrix.map_mul

theorem w981968 {ι κ : Type} (t : Matrix κ ι ℤ) : v341367 (w837720 A.v129527 t) = w837720 A.F t := by
  ext k i
  simp [w837720, v341367]

theorem w531647 (e : ℕ) : w904492.w781849 ((0 : A.v129527), (1 : A.v129527)) e = w837720 A.v129527 (w904492.w781849 ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [w904492.w781849, w837720]

theorem w195949 (w399197 : w218066) (w770440 : w635889 A) {q : Nat.Primes} {n : A.X q}
    (w362117 : A.B.v776336 q n) {s : A.v129527} {Q j : ℕ} (hc : IsCoprime s (Q : A.v129527)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.w901952 q (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) S ≠ ∞) :
    A.B.w689796 q S n ≤ A.B.w689796 q (S ⊓ v747052.Sub.v663963 (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.w689796 q (S.map (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.w901952 q (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := w399197 A.v129527 s Q hc
  obtain ⟨hinv, w000881, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := w904492.w781849 ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := w904492.w781849 (s, (Q : A.v129527)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (v341367 (m (j + 1)))
  have ht' : t = w837720 A.v129527 e₀ * m (j + 1) := by rw [w000881, w531647]
  have w291879 : v341367 t = w837720 A.F e₀ * v341367 (m (j + 1)) := by rw [ht', w395745, w981968]
  have himage : (S.map (v341367 t) : A.M.Sub Unit) = S₁.map (w837720 A.F e₀) := by
    rw [w291879, v747052.Sub.v708928]
  have w884645 : (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : A.M.Sub Unit)).map (v341367 (m (j + 1))) =
      S₁ ⊓ v747052.Sub.v663963 (w837720 A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [w291879, ← v747052.Sub.v915491, v747052.Sub.w394889]
  have hS := w770440.1.w650114 q (m (j + 1)) (m' (j + 1)) S n hinv w362117
  have hK := w770440.1.w650114 q (m (j + 1)) (m' (j + 1)) (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : A.M.Sub Unit)) n
    hinv w362117
  rw [w884645] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.w199037 q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.w922226, (A.v132842 q).w422231]
  have w538769 : A.B.w199037 q (S₁ ⊓ v747052.Sub.v663963 (w837720 A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.w199037 q S₁ ⊓ v747052.Sub.v663963 e₀ ⊥ := by
    rw [A.B.w373948, hbot]
  have hle : (A.B.w199037 q S₁).map e₀ ≤ A.B.w199037 q (S₁.map (w837720 A.F e₀)) := by
    have h := A.B.w432884 q (w837720 A.v129527 e₀) S₁
    rwa [A.B.w687794, w981968] at h
  have w825371 : A.B.op q t (A.B.w199037 q S) ≤ (A.B.w199037 q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.w687794]
    exact v747052.Sub.v146988 _ (A.B.w432884 q _ S)
  have hrel : (A.v132842 q).T.rel (A.B.w199037 q (S₁.map (w837720 A.F e₀))) ((A.B.w199037 q S₁).map e₀) ≤
      A.B.w901952 q t S := by
    rw [w585747.w901952, himage]
    exact w289466.w895721 _ _ w825371
  have w137697 := v556251.w626198 e₀ (A.B.w087250 q S₁).1 (w538769 ▸ (A.B.w087250 q _).1)
    (A.B.w087250 q (S₁.map (w837720 A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [w585747.w689796]
  rw [w538769]
  linarith [ENNReal.toReal_mono hfin hrel]

end w784839

open w784839 in
theorem w659021 : w784839 := by
  intro w399197 A q n s Q j S 𝔓 w770440 w362117 hQ hc hs w601594 hq t
  obtain ⟨w713276, hvol⟩ := w770440.2 t S (j * Real.log Q) (insert q 𝔓) w601594
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => w637982 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := w195949 w399197 w770440 w362117 hc S (w713276 q)
  have hlg : w322504.w553964 (S.map (v341367 t) : A.M.Sub Unit) ≤ 1 := by
    have h := w322504.w367611.monotone (le_top : (S.map (v341367 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [w322504.w038050, Fintype.card_unit, Nat.cast_one, one_mul, A.v296260] at h
  have w351366 : 0 ≤ w155948 A.F := by unfold w155948; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left w351366 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [w653858, w673537]
  push_cast at hvol ⊢
  nlinarith

end w439130.w906888.w682013.v992012
