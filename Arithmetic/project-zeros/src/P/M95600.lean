module

public import P.M13121
public import P.M57401
public import P.M14576

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

private theorem w363605 {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.w342685 a Q α ≤ 2 * Q α := by
  unfold w561867.w342685
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem w388231 {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem w340163 {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    w176568 x T ≤ w176568 x' T := by
  unfold w176568
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem w938745 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] {e : w561867 Pl w776805 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w158765 : a ≤ 2)
    (hT : w648824.w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn) (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J)
    (w476212 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π))) (Z : w889322 w (Box q)) :
    Le (fun b c => w137891 e 1 (fun π => -w563677 e a b c π) b)
      (w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322))
      (w062687 1 e.w011110 (w062687 1 (e.w898953 a wi) (v663963 (e.ex a wi) (e.w142416 ha wi) Z)))
      (w648824.v670591 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have w350689 : 1 ≤ a := ha.1
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w020169 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ w857782 (by norm_num)
  refine ⟨fun d => ?_, fun A X w611673 => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => w137891 e 1 (fun π => w563677 e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [w073549, w978668.w451117]
      convert w978668.w370426 e b using 2
      funext π
      simp
    · simp only [w073549, w978668.w451117]
      convert w978668.w370426 e b using 2
      funext π
      simp
  ·
    have w463283 : ∀ π, sc.T ^ 10 ≤ (e.w342685 a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.w342685 a Q (e.lo π) = Q (e.lo π) / a := by simp [w561867.w342685, w978668.w147656]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast w350689
      rw [hq, Nat.cast_div (w468052.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have w627551 : ∀ π, 4 ≤ e.w342685 a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.w342685 a Q (e.lo π) := by linarith [w463283 π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.w126749.le
    have w551961 : 0 ≤ sc.τ := sc.w282656.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have w251178 : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.w174030
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
        exact (div_le_self he0 w857782).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.w840497.trans ((pow_le_of_le_one (by positivity) (w251178.trans (by norm_num)) (by norm_num)).trans w251178)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * w176568 (2 * (1 / (e.w342685 a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have w646646 : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.w342685 a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ w646646 (w463283 π)
      have := w340163 (x := 2 * (1 / (e.w342685 a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' w404670.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, w650553, w885306, w895458, -⟩ := w379187 sc hT
    have w180603 : (Fintype.card σ : ℝ) ≤ y := hσ.trans w895458
    have w119461 : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have w307765 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) w307765.ne']
      have w667311 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [w869645 α]
    have w071167 : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have w260099 : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (w119461 α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (v908891 (fun o => e.w011110 (A o)) (fun o => e.w011110 (X o))) ≤ sc.G := by
      have hloc : Loc (v908891 (fun o => e.w011110 (A o)) (fun o => e.w011110 (X o))) :=
        v724198.w863886 w611673.1 w611673.1 (fun c _ => (e.w011110 c.1, e.w011110 c.2))
      refine (w340130 hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := w388231 (e.w342685 a Q) (1 + y) (w260099 _ (fun α => w363605 e w158765 Q α))
      have h2 := w388231 (e.w342685 a q) (1 + y)
        (w260099 _ (fun α => (w363605 e w158765 q α).trans (by have := w071167 α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have w466528 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have w300682 : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← w885306, w300682]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.w935568]
    obtain ⟨-, hd⟩ := w454785 e J' (w062687 1 (e.w898953 a wi) (v663963 (e.ex a wi) (e.w142416 ha wi) Z)) w350689
      (A := A) (X := X) w611673 w627551 hδ hH Finset.univ
    have w990265 : (fun o => w502445 e a Finset.univ (A o) (X o)) =
        fun o => w137891 e 1 (fun π => -w563677 e a (A o) (X o) π) (A o) :=
      funext fun o => w839634 e a (A o) (X o)
    rw [w990265, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => w978668.w054057 e h)
    exact hd.trans (w455050 sc hT hPl Fintype.card_pos hσ)

end w920300.w502244.w894803
