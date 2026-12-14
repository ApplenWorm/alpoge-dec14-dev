module

public import P.M41889
public import P.M48366
public import P.M65725
public import P.M95600
public import P.M42605
public import P.M69850
public import P.M09855

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

theorem w519107 {sc : w816080} (hT : w648824.w841544 sc) : 7 * w648824.v670591 sc 2 ≤ w648824.v670591 sc 3 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w428469 : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) w428469 (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsplit : w648824.v670591 sc 2 = w648824.v670591 sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold w648824.v670591
    rw [← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]
    norm_num
  have h3 : 0 ≤ w648824.v670591 sc 3 := Real.rpow_nonneg w404670.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos w404670 _
  rw [hsplit]
  calc 7 * (w648824.v670591 sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = w648824.v670591 sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ w648824.v670591 sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = w648824.v670591 sc 3 := mul_one _

theorem w460527 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.w011110 (w961946 b c) = w961946 (e.w011110 b) (e.w011110 c) := by
  funext α
  by_cases h : e.w417928 α <;> simp [w561867.w011110, w961946, h]

theorem w697506 {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have w990265 : act = act' := funext fun b => funext fun c => he b c
  subst w990265
  exact h

theorem w159458 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] {e : w561867 Pl w776805 σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)]
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w158765 : a ≤ 2) (hT : w648824.w841544 sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn)
    (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J)
    (w476212 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (w262979 : ∀ α, Real.log (e.w342685 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (w661631 R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (w370980 : ∀ α, w.w514595 sc (Q α) (st α))
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : w889322 w (Box q)) {d e₁ : ℝ}
    (hle : Le w961946 (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t w661631 fun v =>
        v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)) Z d)
    (w752278 : w623087 (v663963 (e.ex a wi) (e.w142416 w468052 wi)
        (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t w661631 fun v =>
          v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (w370980 α).tow223076.tow889322)))
        (w655110 e w468052 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)) e₁) :
    Le w961946 (w889322.v361912 fun α => (J' α).tow223076.tow889322)
      (v815277 1 e.w011110 e.w130215 (w062687 1 (e.w898953 a wi) (v663963 (e.ex a wi) (e.w142416 ha wi) Z)))
      (d + 2 * e₁ + w648824.v670591 sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with w789497 | w203449
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X w611673 => ?_⟩
    have hA : (fun o => w961946 (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (w063112.w523873 w611673 ((Equiv.ofBijective _ (w470912 e w468052 wi)).prodCongr
        (Equiv.ofBijective _ (w470912 e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (w752278 A ((w250976 (E := A) (E' := X)).1 w611673).1)
    have h3 : 0 ≤ w648824.v670591 sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have w846707 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have w094685 : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have w350689 : 0 < a := ha.1
    have h1 := w227252 (w257263 (w854150 (w522502 hle
      (Equiv.ofBijective _ (w470912 e w468052 wi))) (e.w142416 ha wi)) w752278) 1 (e.w898953 a wi)
    have hn2 : w623087 (add (w062687 1 (e.w898953 a wi) (v665726 : w889322 w (Box (e.w342685 a q))))
        (v663963 (e.ex a wi) (e.w142416 ha wi) Z))
        (w062687 1 (e.w898953 a wi) (v663963 (e.ex a wi) (e.w142416 ha wi) Z)) 0 := by
      intro X _
      simp [add, w062687, v665726, w889322.w883630, w305512, w661912]
    have h2 := w958393 (v455543 (v583211 ha w468052 w158765 hT hσ hw hwH w691000 w328243 w513829 w476212 hQ w869645 J' w757713)
      (v663963 (e.ex a wi) (e.w142416 ha wi) Z)) hn2
    have h4 := w456179.w440083 ha w468052 w158765 hT hσ hQ w869645 w262979 wi J' w757713 (w172352 h1 h2)
    have h5 := w053567 h4 h4.1 1 e.w011110 e.w011110 (fun u v => w961946 v u)
      (fun u => (w126060 (Q := e.w342685 a Q) u).1) (fun b c => by
        rw [w978668.w471835, w460527])
    have w911673 := w257263 h5
      (w047480 ha w468052 w158765 hT hlo hσ hw hwH w691000 w328243 w513829 w476212 hQ w869645 J' w757713)
    have w376869 := w697506 (act' := w961946) (w172352 w911673
      (w938745 ha w468052 w158765 hT hσ hw hwH w691000 w328243 w513829 w476212 hQ w869645 J' w757713 Z))
      (fun b c => w238646 e w350689 (fun π => w094685 _) b c)
    have w004267 := w053567 w376869 (fun c => w126060 c) 1 e.w130215 e.w130215 (fun u v => w961946 v u)
      (fun u => (w126060 (Q := e.w342685 a Q) u).1) (fun b c => w045165 e b c)
    have w206190 := w257263 (w920738 w004267 1)
      (w408991 ha w468052 w158765 hT hσ hw hwH w691000 w328243 w513829 w476212 hQ w869645 J' w757713)
    refine w879698 w206190 ?_
    have w746569 := mul_le_mul_of_nonneg_right (w519107 hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have w846707 : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end w920300.w502244.w894803
