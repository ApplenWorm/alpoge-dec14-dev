module

public import P.M45919
public import P.M06834
public import P.M84754
public import P.M07097
public import P.M26028

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

def w100524 (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] w320320

private def v236714 (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def w911439 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, v236714 s (node v)

private def w043798 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => w911439 node s / (c - s))

private def w868153 (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma w720654 (x : OnePoint ℤ) (s : ℤ) :
    (w837720 ℚ (w100524 x)) 0 0 * (s : ℚ) + (w837720 ℚ (w100524 x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [w100524, w837720]
  | coe c => simp [w100524, w837720, w320320]; ring

private lemma w052263 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : v746865} (E : w494126 A k)
    (w101753 : ∀ v, E.w858857 v = w100524 (node v)) (hoff : E.w932892 ((s : ℚ), 1)) (v : Fin k) : v236714 s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [w904492.v999155.v957874, E.cast v, w101753 v] at h
  simp only at h
  rw [w720654] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [v236714]
  | coe c =>
    rw [hx] at h
    simp only [v236714, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma w809252 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : v746865} (E : w494126 A k)
    (w101753 : ∀ v, E.w858857 v = w100524 (node v)) (hoff : E.w932892 ((s : ℚ), 1)) : w911439 node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => w052263 node s E w101753 hoff v

private lemma w365306 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ w911439 node s := by
  have : v236714 s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma w698168 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : w911439 node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (w043798 node s) := by
  intro v w h
  apply hinj
  unfold w043798 at h
  induction w573381 : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [w573381, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := w365306 node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [w573381, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := w365306 node s v c w573381
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [w573381, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := w365306 node s v c w573381
      obtain ⟨q', hq'⟩ := w365306 node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : w911439 node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : w911439 node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have w190203 : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ w190203 this
      have : c = c' := by omega
      rw [this]

private lemma w734128 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : w911439 node s ≠ 0) (v : Fin k) :
    |w043798 node s v| ≤ ((w911439 node s).natAbs : ℤ) := by
  unfold w043798
  induction w573381 : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := w365306 node s v c w573381
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma w627515 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((w911439 node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((w911439 node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, w911439, Finset.abs_prod]
    calc ∏ v, |v236714 s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction w573381 : node v using OnePoint.rec with
          | infty => simp [v236714]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [v236714, OnePoint.elim_some]
            have := hn v c w573381
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def w435865 {A : v746865} {k : ℕ} (E : w494126 A k) (s M : ℤ) (hM : M ≠ 0) : w904492.v999155 A.M k where
  g v := E.g v * w868153 s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [w868153, Matrix.det_fin_two_of] using hM'
  w560302 := by
    intro v w hvw h
    apply E.w560302 hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, w868153, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def w279462 {A : v746865} {k : ℕ} (E : w494126 A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    w494126 A k where
  g v := w837720 ℚ (w320320 (n v))
  det v := by simp [w837720, w320320, Matrix.det_fin_two]
  w560302 := by
    intro v w hvw h
    apply hn.ne hvw
    simp [w837720, w320320] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  w858857 v := w320320 (n v)
  cast _ := rfl
  one v := by simp [w320320, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, v232916 (w320320 (n v))
  bound v := Finset.single_le_sum (f := fun v => v232916 (w320320 (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma w542997 {A : v746865} {k : ℕ} (E : w494126 A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (w101753 : ∀ v, E.w858857 v = w100524 (node v)) (hoff : E.w932892 ((s : ℚ), 1)) :
    E.v892529 ((s : ℚ), 1) = (w279462 E (w043798 node s)
      (w698168 node s (w809252 node s E w101753 hoff) hinj)).v892529 (1, 0) := by
  have hM := w809252 node s E w101753 hoff
  set E2 := w279462 E (w043798 node s) (w698168 node s hM hinj) with w238992
  have w406270 : E2.w932892 ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [w904492.v999155.v957874, E2, w279462, w837720, w320320]⟩
  rw [← E.tov999155.w775319 hoff, ← E2.tov999155.w775319 w406270]
  have w557112 : (w868153 s (w911439 node s)).det ≠ 0 := by
    have hM' : (w911439 node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [w868153, Matrix.det_fin_two_of] using hM'
  have h2 := w904492.w385312 E.tov999155 (w435865 E s (w911439 node s) hM) (w868153 s (w911439 node s)) w557112
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (w435865 E s (w911439 node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction w573381 : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, w279462, w435865, E.cast v, w101753 v, w573381, w100524, w043798, w868153, w837720, w320320,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := w365306 node s v c w573381
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have w495259 : w043798 node s v = q := by simp [w043798, w573381, hq, Int.mul_ediv_cancel_left _ hc]
      have w890153 : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, w279462, w435865, E.cast v, w101753 v, w573381, w100524, w868153, w837720, w320320,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, w279462, w435865, E.cast v, w101753 v, w573381, w100524, w868153, w837720, w320320,
          Matrix.mul_apply, Fin.sum_univ_two, w495259, hq]
        field_simp
        ring
  have h3 := w904492.w519466 (w435865 E s (w911439 node s) hM) E2.tov999155 (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, w279462, w435865]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, w560912.w352774] at h3
  rw [h3, h2]
  simp [w868153]

private lemma w226765 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : w911439 node s ≠ 0) :
    Real.log (2 * ((w911439 node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := w627515 node s H hH hn
  push_cast at hb
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((w911439 node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((w911439 node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((w911439 node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((w911439 node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((w911439 node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((w911439 node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem w269197 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.w858857 v = w100524 (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.w932892 ((s : ℚ), 1) →
      d.D (E.v892529 ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, w225675 (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, w819175⟩ := w613337
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn w101753 hR hR1 hoff
  have hM := w809252 node s E w101753 hoff
  have w376249 := w698168 node s hM hinj
  have hM1 : 1 ≤ (w911439 node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := w819175 A d k (w279462 E (w043798 node s) w376249) (w043798 node s) (w911439 node s).natAbs R hk w376249 hM1
    (fun v => w734128 node s hM v) (fun _ => rfl) hR hR1
  rw [w542997 E node s hinj w101753 hoff]
  have hL := w226765 node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, w225675 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have w262360 : 0 ≤ Real.log (2 * ((w911439 node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((w911439 node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have w532320 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w221876 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, w225675 (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, w225675 (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((w911439 node s).natAbs : ℝ)) * ∑ v, w225675 (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, w225675 (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((w279462 E (w043798 node s) w376249).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, w225675 ((w279462 E (w043798 node s) w376249).z v) ^ 2 = ∑ v, w225675 (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end w978382

end w920300.w403676
