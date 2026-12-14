module

public import P.M13121
public import P.M13521
public import P.M52599
public import P.M94378
public import P.M54249
public import P.M41127
public import P.M01722
public import P.M92004
public import P.M10559
public import P.M19347
public import P.M10674
public import P.M81169
public import P.M62551

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803.w772507

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795


namespace w095787

theorem w329387 {w : w883580.w178017} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : w530770 b u ≤ w530770 F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * w225675 u * ε + ε ^ 2 - 2 * w530770 u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ w225675 u := by
    have h := w903466.w933315 (u ⊞₂ v) F v F
    have h' := w903466.w933315 u v 0 v
    rw [w903466.w305512, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ w225675 u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (w225675 u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := w903466.v758105 ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := w903466.v758105 ((u ⊞₂ v) ⊞₂ F) b
  have w694113 := w903466.w909958 b u
  have w674330 := w903466.w828581 ((u ⊞₂ v) ⊞₂ F) b u
  have w399631 := w903466.w828581 u (u ⊞₂ v) F
  have w514551 := w357961.w903466.w539883.w319931 u v
  have c1 := w903466.w044525 ((u ⊞₂ v) ⊞₂ F) u
  have c2 := w903466.w044525 F u
  linarith

theorem w645878 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : w131897 → Box Q} (hX : w369767 X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : w369767 (v908891 (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    w063112.w523873 hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have w713276 : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (w250976.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, w713276⟩

theorem w066129 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : w561867 Pl w776805 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (w468052 : e.w077896 a Q) (w158765 : a ≤ 2) (hT : w648824.w841544 sc) (hlo : 3 ≤ sc.lo)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : w131897 → Box (e.w342685 a Q)) (hX : w369767 X) (π : Pl) :
    dist ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o)) ⊞₂ w851296 w.A.tow058570 (fun o => X o (e.up π)))
      ((J' (e.lo π)).tow223076.tow889322.Y (fun o => X o (e.lo π)) ⊞₂
        w851296 w.A.tow058570 (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have w327966 : ∀ α, w369767 fun o => X o α := (w834876.1 hX).1
  have hI := w645878 (e := e) hX π
  have w800715 : w369767 fun o => w208934 e a π (X o) :=
    w723595 (w550591 e w468052 π) X hX
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hqa : e.w342685 a Q (e.up π) = a * Q (e.up π) := by simp [w561867.w342685, w561867.up]
  have w102908 : e.w342685 a Q (e.lo π) = Q (e.lo π) / a := by simp [w561867.w342685, w561867.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.w694196 P hP).1
    rcases (show a = 1 ∨ a = 2 by have := w468052.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.w342685 a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have w307765 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log w307765]; exact Real.exp_le_exp.2 (w869645 _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast w158765
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have w715732 : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have w098450 := w648824.w662499.w395087 w715732
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe w307765.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : v780494 (fun o => w136914 (fun o => w208934 e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * w136914 (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, w136914 (fun o => w208934 e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * w136914 (fun o => X o (e.lo π)) o := by
      intro o
      have w573381 : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq w102908
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ w468052.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (w468052.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ w573381
        omega
      simp only [w136914, w208934, w561867.w146183, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [v724198.w206529 (fun o ho => ho (heq o))]
    linarith [sc.w282656]
  exact v476208.w991921 w (w757713 π) (J' (e.lo π)) w468052.1 hcop (w327966 _).1 hcard (w327966 _) hI
    (fun L : ZMod (e.w342685 a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) w800715 hpr

end w095787

namespace w539482

theorem w178956 {T e d nu w733006 w442658 : ℝ} (w835104 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (w948946 : 0 ≤ nu) (w247376 : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (w986560 : 0 ≤ w733006)
    (w867565 : w733006 ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * w733006) ≤ w442658) (w579870 : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * w442658) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w098450 : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w414016 : 2 * T ≤ T ^ 2 := by nlinarith
  have w684528 : nu ≤ T := by
    rw [← Real.sqrt_sq w948946, ← Real.sqrt_sq w404670.le]; exact Real.sqrt_le_sqrt (by linarith)
  have w998987 : w733006 ≤ T := by
    rw [← Real.sqrt_sq w986560, ← Real.sqrt_sq w404670.le]; exact Real.sqrt_le_sqrt (by linarith)
  have w904120 : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg w404670.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ w857782
    nlinarith
  have w299581 : (2700 : ℝ) ≤ T ^ 17 := w835104.trans (le_self_pow₀ w857782 (by norm_num))
  have w166399 : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left w299581 (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have w469865 : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left w684528 (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left w998987 (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w958299 : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq w579870, ← Real.sqrt_sq (inv_pos.2 w404670).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact w958299.trans hTi

end w539482

theorem w390293 {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype w776805] {e : w561867 Pl w776805 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a q) (w468052 : e.w077896 a Q) (w158765 : a ≤ 2)
    (hT : w648824.w841544 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (w691000 : 1 ≤ Hn) (w328243 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (w513829 : 4 ≤ J)
    (w476212 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.w514595 sc (e.w342685 a Q α) (st' α)) (w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : w131897 → Box (e.w342685 a Q)) (hX : w369767 X) (π : Pl) :
    dist (((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π)) ⊞₂
          (w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o))) ⊞₂
          w851296 w.A.tow058570 (fun o => X o (e.up π)))
      (((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).tow223076.tow889322.Y (fun o => X o (e.lo π))) ⊞₂
          w851296 w.A.tow058570 (fun o => X o (e.up π))) ≤ w648824.v670591 sc 1 := by

  classical
  have w327966 : ∀ α, w369767 fun o => X o α := (w834876.1 hX).1
  have hI := w095787.w645878 (e := e) hX π
  have w587936 : Loc (fun o => X o (e.up π)) := (w327966 _).1
  have w800715 : w369767 fun o => w208934 e a π (X o) := w723595 (w550591 e w468052 π) X hX
  have w186282 : v050344 (fun o => X o (e.up π)) ((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).tow223076.tow889322.fix _ (w327966 _)
  have w582592 : v050344 (fun o => X o (e.lo π)) ((J' (e.lo π)).tow223076.tow889322.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).tow223076.tow889322.fix _ (w327966 _)
  have w799173 : w521195 ((J' (e.lo π)).tow223076.tow889322.Y (fun o => X o (e.lo π))) :=
    w755866 w.A.prod ((J' (e.lo π)).tow223076.tow889322.mean _ (w327966 _))
  have w190356 : v050344 (fun o => X o (e.up π)) (w851296 w.A.tow058570 (fun o => X o (e.up π))) := w866599 w587936
  have hb := w368836.w627729 hI w799173 w582592 w190356 w186282
  have w640889 := (w408906 hI w799173 w582592 w190356 w186282).2
  have w584730 := (w408906 hI w799173 w582592 w186282 w190356).2
  have w020787 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) w691000) (Nat.cast_nonneg _))
      (w476212 π)
  have w752278 := w095787.w066129 w468052 w158765 hT hlo w869645 J' w757713 X hX π
  have hip := w034346.w731152 w468052 w158765 hT hlo w020787 w869645 J' w757713 X hX π
  have hsq := w095787.w329387 ((J' (e.up π)).tow223076.tow889322.Y (fun o => X o (e.up π)))
    ((w757713 π).tow223076.tow889322.Y (fun o => w208934 e a π (X o)))
    ((J' (e.lo π)).tow223076.tow889322.Y (fun o => X o (e.lo π)) ⊞₂ w851296 w.A.tow058570 (fun o => X o (e.up π)))
    (w851296 w.A.tow058570 (fun o => X o (e.up π))) w752278 hb.le
  rw [← w640889, w903466.w661912 (w851296 w.A.tow058570 (fun o => X o (e.up π))), w584730, w903466.w661912
    ((J' (e.lo π)).tow223076.tow889322.Y (fun o => X o (e.lo π)))] at hsq
  have w247376 := w648824.w348364.w929673 hT (J' (e.up π)) (w327966 (e.up π))
  have w867565 := w648824.w348364.w929673 hT (w757713 π) w800715
  have w229248 : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact w539482.w178956 w229248 sc.w126749.le hT.2.2 (w603083 _) w247376 (w603083 _) w867565 hip dist_nonneg hsq

end w920300.w502244.w894803.w772507
