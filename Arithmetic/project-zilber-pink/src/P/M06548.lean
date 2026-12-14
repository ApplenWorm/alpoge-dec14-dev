module
public import P.M25131
public import P.M83406
public import P.M42902
public import P.M01379
public import P.M34812
public import P.M04316
public import P.M99479
public import P.M49581
public import P.M20613
public import P.M54693

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961
namespace w432674
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w797744 {k : ℕ} (E : h.w555175 k) (e : ℕ) : h.W.v968609 (E.w915440 e) := by
  unfold w904492.v999155.w915440
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem w973527 (Q e : ℕ) :
    toF (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) e) = w904492.w781849 ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, w904492.w781849]

omit [IsGalois ℚ L] in
theorem w903426 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have w928854 : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [w904492.w781849, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, w928854]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem w623722 {k : ℕ} (E : h.w555175 k) {p : L × L} (hp : E.w932892 p) (j : ℕ) :
    (E.v892529 p).step ((E.w492462 : ℝ) - j) = (E.w915440 (j + 1)).map (w904492.w781849 p (j + 1)) := by
  rw [E.tov999155.w542641 hp, w904102.w848673 h E (j := j) (a := (E.w492462 : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem w139656 {k : ℕ} (E : h.w555175 k) {p : L × L} (hp : E.w932892 p) (j : ℕ) :
    w322504.w553964 ((E.v892529 p).step ((E.w492462 : ℝ) - j)) = E.w687699 (j + 1) := by
  rw [w623722 h E hp j, ← E.tov999155.w203641 (j + 1) hp, (E.tov999155.w629235 (j + 1)).w453610 hp.1,
    E.tov999155.w541162]

theorem w611242 {k : ℕ} (E : h.w555175 k) (j : ℕ) :
    w322504.w553964 (E.w915440 (j + 1)) = w322504.w553964 (E.w915440 j) + E.w687699 (j + 1) := by
  simp [w904492.v999155.w687699]

theorem w598393 {k : ℕ} (E : h.w555175 k) (e : ℕ) :
    e * E.w687699 e - (E.tov999155.w629235 e).v201174 ≤ w322504.w553964 (E.tov999155.w977455 e e) := by
  have hm := (E.tov999155.w629235 e).w934474
  have ht := (E.tov999155.w722305 e).v840176
  have := hm.ge_of_tendsto ht e
  rw [E.tov999155.w541162] at this
  have hb : (E.tov999155.w629235 e).b e = E.tov999155.w977455 e e := rfl
  rw [hb] at this
  linarith

theorem w820859 (S : h.W.M.Sub Unit) : w322504.w553964 S ≤ 1 := by
  calc _ ≤ w322504.w553964 (⊤ : h.W.M.Sub Unit) := w322504.w367611.monotone le_top
    _ = 1 := by rw [w322504.w038050, h.W.mass]; simp

theorem w451848 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.w492462 →
    h.w445346 (E.w915440 (j + 1)) - h.w445346 (E.w915440 j) - Real.log Q * (E.tov999155.w629235 (j + 1)).v201174 -
        c * ((E.w492462 : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.w492462 : ℝ) + 1)) ≤
      h.w445346 ((E.v892529 ((Q : L), 1)).step ((E.w492462 : ℝ) - j)) := by
  obtain ⟨w930378, w214987, w157548⟩ := w134746.w533150 h
  obtain ⟨w809109, w916902, hnorm⟩ := w233020.w067184 h
  have w432820 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  refine ⟨Real.log w809109 + 8 + 4 * w930378, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.w932892 ((Q : L), 1) := w904102.w903612 h E hg hQ
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have w128625 : 0 < w809109 * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos w332728 j)
  have hN : w027489 (v675756 h.b (toF (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (w809109 * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => w903426 hQ j u i)
  have hvol := h.toExt.w101234 (E.w915440 (j + 1)) (w797744 h E (j + 1)) _ w128625 hN
  rw [w973527, w046700.w495020 h E hp j, ← w623722 h E hp j] at hvol
  have w441061 := w157548 (E.w915440 j) (w797744 h E j) hQ
  have w240723 := w062167.w745735 h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := w139656 h E hp j
  have h3 := w598393 h E (j + 1)
  have h4 := w611242 h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have w110434 := congrArg (Real.log Q * ·) h4
  have w587115 : Real.log (w809109 * (Q : ℝ) ^ j) = Real.log w809109 + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos w332728 j).ne', Real.log_pow]
  rw [w587115, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 w110434
  have hρ : E.w687699 (j + 1) ≤ 1 := by rw [← hlg]; exact w820859 h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.w492462 : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.w492462 : (0 : ℝ) ≤ E.w492462)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.w492462 : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.w492462 := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.w492462 : ℝ) + 1) := by nlinarith
  have w762398 : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.w492462 : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have w428469 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have w848464 : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.w492462 : ℝ) + 1)) := le_trans w428469 w762398
  set m : ℝ := (E.w492462 : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have w633831 : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 w848464
  have w076113 : Real.log w809109 * E.w687699 (j + 1) ≤ Real.log w809109 * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) w432820
  have w575453 : w894435 (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold w894435
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have w308160 : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl w308160 (by positivity)
  have w714531 : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have w835975 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have w760782 : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm w714531 w835975 (by linarith)
  have w854438 : w930378 * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * w930378 * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have w333680 : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have w113289 : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have w574162 : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 w113289
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have w308160 : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc w930378 * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ w930378 * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 w214987) hl w308160 (by positivity)
      _ = 4 * w930378 * m * ℓ := by ring
  linarith

end w432674
end w883580.Field
