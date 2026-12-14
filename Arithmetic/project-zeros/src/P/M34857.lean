module

public import P.M13121

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803.w434618

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

variable {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ)
  {Q' : σ → ℕ}

theorem w121026 (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    w137891 e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [w137891, w561867.up]

theorem w258211 (c : Pl → ℤ) (b : Box Q') (π : Pl) : w137891 e 0 c b (e.lo π) = b (e.lo π) := by
  simp [w137891, w561867.lo]

theorem w880271 (c : Pl → ℤ) (b : Box Q') (i : w776805) :
    w137891 e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [w137891]

theorem w451117 (c c' : Pl → ℤ) (b : Box Q') :
    w137891 e 0 c (w137891 e 0 c' b) = w137891 e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show w137891 e 0 c (w137891 e 0 c' b) (e.up π) = w137891 e 0 (c + c') b (e.up π)
      rw [w121026, w121026, w121026, Pi.add_apply, Int.cast_add]
      abel
    · show w137891 e 0 c (w137891 e 0 c' b) (e.lo π) = w137891 e 0 (c + c') b (e.lo π)
      rw [w258211, w258211, w258211]
  · rw [w880271, w880271, w880271]

theorem w370426 (b : Box Q') : w137891 e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [w137891]
  split <;> simp

theorem w241410 (c : Pl → ℤ) : Function.Bijective (w137891 (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨w137891 e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [w451117, neg_add_cancel, w370426]
  · rw [w451117, add_neg_cancel, w370426]

theorem w238070 {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section w545488
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem w770412 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.w342685 a q (e.up π) = a * q (e.up π) := by
  simp [w561867.w342685, w561867.up]

theorem w944671 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.w342685 a Q)) (π : Pl) : e.w146183 a (w137891 e 0 c b) π = e.w146183 a b π := by
  unfold w561867.w146183
  rw [w258211, w121026, w238070 ⟨Q (e.up π), w770412 e a Q π⟩ _ (hc π)]

def w879381 : Fin 3 → ℤ := ![0, 1, -1]

theorem w394903 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (w350689 : 1 ≤ a)
    (w158765 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn)
    (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J) (c : Box (e.w342685 a q)) (π : Pl) :
    -1 ≤ e.w922134 a wi c π ∧ e.w922134 a wi c π ≤ 1 := by
  unfold w561867.w922134
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with w948063
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with w660390
  set L : ℤ := ((c (e.up π)).val : ℤ) with w546845
  have hY : Y < q (e.up π) := by rw [w948063]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [w660390]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (w770412 e a q π)
    rw [w546845]; exact_mod_cast h1
  have w597482 : 0 ≤ Y := by rw [w948063]; positivity
  have w966046 : 0 ≤ X := by rw [w660390]; positivity
  have w262360 : 0 ≤ L := by rw [w546845]; positivity
  have w396826 : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w688553 : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have w978978 : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have w669239 : (0 : ℝ) ≤ X := by exact_mod_cast w966046
    have w880796 : (a : ℝ) ≤ 2 := by exact_mod_cast w158765
    have w951264 : (1 : ℝ) ≤ a := by exact_mod_cast w350689
    have w113528 : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have w947938 : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast w396826
    have w578959 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := w328243 π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) w578959]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast w688553
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast w350689
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with w296089
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with w070265
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [w296089]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast w350689)
    rw [w070265]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [w070265]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem w113959 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (w350689 : 1 ≤ a)
    (w158765 : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn)
    (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J) (c : Box (e.w342685 a q)) (π : Pl) :
    e.w922134 a wi c π = w879381 (e.w898953 a wi c π) := by
  obtain ⟨h1, h2⟩ := w394903 e w350689 w158765 hw hwH w691000 w328243 w513829 c π
  unfold w561867.w898953
  split_ifs with h0 w860464
  · simp [w879381, h0]
  · simp [w879381, w860464]
  · simp [w879381]; omega

end w545488

end w920300.w502244.w894803.w434618
