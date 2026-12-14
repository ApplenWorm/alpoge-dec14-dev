module

public import P.M21861

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem w537286 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    w023137 C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc w023137 C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold w023137; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem w892685 {k : ℕ} (E : v746865.w494126 A k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.w932892 (v385319 (Q, 1)) :=
  w114461 E.tov999155 (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem w482066 (hA : w339979 d C) {k : ℕ} (E : v746865.w494126 A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (w225675 (E.v892529 (v385319 (Q, 1))).w219048 * (∑ v, w225675 (E.z v).w219048 - w225675 (E.v892529 (v385319 (Q, 1))).w219048)) +
      (k + 1) * w023137 C k R E.H := by
  obtain ⟨main, w607123, -⟩ := hA.w720736 E R (Q, 1) (.triv A) hR isCoprime_one_right (w892685 E hg hQ)
    (by simp [v746865.v001272.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have w514497 : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [v746865.w494126.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w607123 v
  rw [w514497] at main
  simp only [d.w115126, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem w822944 (hA : w339979 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ {k : ℕ} (E : v746865.w494126 A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (w225675 (E.v892529 (v385319 (Q, 1))).w219048 * (∑ v, w225675 (E.z v).w219048 - w225675 (E.v892529 (v385319 (Q, 1))).w219048)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [w194841 (8 * C), w194841 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (w482066 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ w023137 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold w023137
    positivity
  calc (k + 1) * w023137 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact w537286 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring

def w220366 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.w152852 (z v)) (hz : ∀ v, w904492.w327685 (z v) R) :
    v746865.w494126 A k where
  tov999155 := w480057 (fun v w h => by simpa [v272779, Fin.ext_iff] using h) z R hz
  w858857 v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include h₀

theorem w197660 (C₁ : ℝ) : ∀ᶠ s : Sc in v620471, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    w953472 (s.w109547 1) fun p : w353565 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [w082124 h₀, w163605 (2 * C₁ + 2), w687751 1 2, w580555] with s hn hC h2 ⟨ht, w326185, w308795⟩ k Q hQ hk w463900
  have hl : 0 < s.lam := by linarith
  have w513829 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, w953472 (s.w109547 2) fun p : w353565 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine w953472.w162647 (by omega) ?_
    have w573381 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans w308795)
    have w961853 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.w109547 2 * s.J ^ 9 := by
      rw [Sc.w109547, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ w513829 (by norm_num)
    have h₃ : 0 ≤ s.w109547 2 := by unfold Sc.w109547; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.w109547 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (w953472.w104199 one).mono ?_ fun _ h => h
  calc k * s.w109547 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.w109547; gcongr
    _ = s.w109547 1 := by unfold Sc.w109547; field_simp

include hA
theorem w907836 : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.w152852 z ∧ w904492.w327685 z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.v463997| ≤ 2 ∧ d.D z ≤ lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      w953472 (s.w109547 1) fun p : w353565 C₀ s.J => ∀ a b, dist (A.w420401 p.1 z) (w170394 s.v066965 s.lam • (a ⊞₂ b)) ≤
        lo s.v066965 s.lam * (dist (A.w420401 p.1 y₁) a + dist (A.w420401 p.1 y₂) b) + 3 := by
  obtain ⟨C', w046396⟩ := w508889 hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [w046396, w889128, w861565 8 1, w580555] with s w046396 hw w376869 ⟨ht, w326185, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ w731726 w027689
  rw [pow_one] at w046396 w376869
  have hlo : 0 ≤ lo s.v066965 s.lam := by linarith [hw.w406919]
  have e : (w170394 s.v066965 s.lam : ℝ) = lo s.v066965 s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, w418967⟩ := w046396 y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) w731726 w027689
  obtain ⟨z, fin, w484530, hD, w305471, mean⟩ := (hw₀.smul hA (w170394 s.v066965 s.lam)).v189190 hA one_pos
    (Nat.le_ceil (w170394 s.v066965 s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, w438137.1 w484530, ?_, by simpa using mean, e ▸ hD, w418967.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.v066965 s.lam * s.w109547 1 ≤ 1 := by
      rw [Sc.w109547, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (w586893 p.1 _ _).trans w305471
    rw [v746865.w817772] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (w933315 _ _ a b))
    have h₅ := dist_triangle (A.w420401 p.1 z) (w170394 s.v066965 s.lam • A.w420401 p.1 w) (w170394 s.v066965 s.lam • (a ⊞₂ b))
    rw [w903466.v039638, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem w463521 (C₁ : ℝ) : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    w953472 (2 * s.w109547 1) fun p => ∀ x, dist (A.w420401 p.1 ((w220366 z R hf hz).v892529 (v385319 (Q, 1))))
      ((𝒮 p).v133105 (w512847 p.1 (v272779 k) x Q)) ≤ ∑ v, dist (A.w420401 p.1 (z v)) ((𝒮 p).v133105 (x v)) + 1 := by
  filter_upwards [w396236 hA h₀ 5, w197660 h₀ C₁, w705811, w580555]
    with s w423081 hdvd ⟨_, _, _, anti⟩ ⟨ht, w326185, w308795⟩ 𝒮 k z R Q hf hz hQ hk hR w463900 hD
  have hl : 2 ≤ s.lam := ht.trans w326185
  have w492462 : ((w220366 z R hf hz).w492462 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (w220366 z R hf hz).w492462 = k * R := by simp [w904492.v999155.w492462, w220366, w480057]
    rw [this, Nat.cast_mul]
    gcongr
  have w423081 := w423081 (w220366 z R hf hz) (w492462.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (w423081.v873474 (hdvd k Q hQ hk w463900)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (w308795.trans (this.trans p.2.1))
    let D := w480057 (M := (A.res p.1).M) (w224038 _ p.1 hkp) (fun v => A.w420401 p.1 (z v)) R
      fun v => v746865.w267651 _ (hz v)
    have off : D.w932892 ((Q : ℤ), (1 : ℤ)) := w114461 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := w348189 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.w109547 5 ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((w220366 z R hf hz).H : ℝ) * (w220366 z R hf hz).w492462 ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end w357961.w080701.v645675
