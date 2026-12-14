module
public import P.M75466

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w339979 IsRat w082124 w508889 w396236 w586893)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w953472
export _root_.w357961.w080701.w953472 (w104199 w162647)
end w357961.w534253.w357961.w080701.w953472
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (w109547)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.v645675
open _root_.w357961 _root_.w357961.w080701
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem w537286 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : w023137 C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold w023137
  linarith

theorem w892685 {k : ℕ} (E : v746865.w494126 A k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.w932892 (v385319 (Q, 1)) := by
  have h := w114461 E.tov999155 (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [v385319] using h

theorem w482066 (hA : w339979 d C) {k : ℕ} (E : v746865.w494126 A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (w225675 (E.v892529 (v385319 (Q, 1))).w219048 *
        (∑ v, w225675 (E.z v).w219048 - w225675 (E.v892529 (v385319 (Q, 1))).w219048)) + (k + 1) * w023137 C k R E.H := by
  have w774704 : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [w774704, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [v746865.w494126.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.w720736 E R ((Q : ℤ), 1) (v746865.v001272.triv A) hR isCoprime_one_right
    (w892685 E hg hQ) (by simp [v746865.v001272.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.w115126] at h₁
  rw [w774704] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem w822944 (hA : w339979 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ {k : ℕ} (E : v746865.w494126 A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (w225675 (E.v892529 (v385319 (Q, 1))).w219048 *
        (∑ v, w225675 (E.z v).w219048 - w225675 (E.v892529 (v385319 (Q, 1))).w219048)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [w194841 (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk w428503
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := w482066 hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (w537286 hC hlc hk w428503) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def w220366 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.w152852 (z v))
    (hz : ∀ v, w904492.w327685 (z v) R) : v746865.w494126 A k where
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

theorem w197660 (C₁ : ℝ) : ∀ᶠ s : Sc in v620471, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    w953472 (s.w109547 1) fun p : w353565 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [w082124 h₀, w580555, w163605 (2 * (|C₁| + 1))]
    with s hn ⟨ht, w326185, w308795⟩ w513829 k Q hQ hk w463900
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ w716020 C₀ s.J := by
    have w632629 : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul w513829 (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) w632629
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le w308795 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (w953472.w104199 fun v : Fin k => w953472.w162647 (ε := s.w109547 2) (by omega) ?_).mono ?_
    fun _ => id
  · have w573381 : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.w109547, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.w109547, Sc.w109547, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem w907836 : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.w152852 z ∧ w904492.w327685 z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.v463997| ≤ 2 ∧ d.D z ≤ lo s.v066965 s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      w953472 (s.w109547 1) fun p : w353565 C₀ s.J => ∀ a b, dist (A.w420401 p.1 z) (w170394 s.v066965 s.lam • (a ⊞₂ b)) ≤
        lo s.v066965 s.lam * (dist (A.w420401 p.1 y₁) a + dist (A.w420401 p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := w508889 hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, w889128, w861565 8 1, w028810 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ w731726 w027689
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.v066965 s.lam := by linarith [hw.w406919]
  have w378106 : ((w170394 s.v066965 s.lam : ℝ≥0) : ℝ) = lo s.v066965 s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, w447218, -, w072617⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) w731726 w027689
  have hs := w447218.smul hA (w170394 s.v066965 s.lam)
  rw [w378106] at hs
  set ρ := ⌈lo s.v066965 s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have w150613 : 0 ≤ lo s.v066965 s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, w484530, hD, w305471, mean⟩ := hs.v189190 hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.v066965 s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, w438137.1 w484530, ?_, by linarith, hD,
    w072617.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one w150613
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.w420401 p.1 (w170394 s.v066965 s.lam • w)) (w170394 s.v066965 s.lam • (a ⊞₂ b)) ≤
        lo s.v066965 s.lam * (s.w109547 1 + (dist (A.w420401 p.1 y₁) a + dist (A.w420401 p.1 y₂) b)) := by
      rw [v746865.w817772, w903466.v039638, w378106]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (w933315 _ _ _ _))) hlo
    have e₃ : lo s.v066965 s.lam * s.w109547 1 ≤ 1 := by
      rw [Sc.w109547, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [w586893 p.1 z (w170394 s.v066965 s.lam • w),
      dist_triangle (A.w420401 p.1 z) (A.w420401 p.1 (w170394 s.v066965 s.lam • w)) (w170394 s.v066965 s.lam • (a ⊞₂ b))]

theorem w463521 (C₁ : ℝ) : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    w953472 (2 * s.w109547 1) fun p => ∀ x, dist (A.w420401 p.1 ((w220366 z R hf hz).v892529 (v385319 (Q, 1))))
      ((𝒮 p).v133105 (w512847 p.1 (v272779 k) x Q)) ≤ ∑ v, dist (A.w420401 p.1 (z v)) ((𝒮 p).v133105 (x v)) + 1 := by
  filter_upwards [w396236 hA h₀ 5, w197660 h₀ C₁, w580555, w705811] with
    s fib nd ⟨ht, w326185, w308795⟩ ⟨_, _, w836213, w580180⟩ 𝒮 k z R Q hf hz hQ hk hR w463900 hD
  set E := w220366 z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have w181890 : (E.w492462 : ℝ) = k * R := by simp [E, w904492.v999155.w492462, w220366, w480057]
  have hH : E.H = k := rfl
  have w942730 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have w356582 : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have w406896 : Real.log (2 * E.H * E.w492462) ≤ s.lam ^ 5 := by
    rw [w181890, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.w109547 1 ≤ 1 := by rw [Sc.w109547, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have w874698 := w580180 (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [w181890]; nlinarith) w406896 hD).v873474 (nd k Q hQ hk w463900)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (w308795.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : w904492.v999155 (A.res p.1).M k :=
    w480057 (w224038 _ p.1.1 hkp) (fun v => A.w420401 p.1 (z v)) R
      fun v => v746865.w267651 _ (hz v)
  have off : E'.w932892 (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    w114461 E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.v892529 ((Q : ℤ), (1 : ℤ))) ((𝒮 p).v133105 (w512847 p.1 (v272779 k) x Q)) ≤
      ∑ v, dist (A.w420401 p.1 (z v)) ((𝒮 p).v133105 (x v)) :=
    w348189 (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.w420401 p.1 (E.v892529 (v385319 ((Q : ℤ), 1)))) (E'.v892529 ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).v133105 (w512847 p.1 (v272779 k) x Q))]

end w357961.w534253.w357961.w080701.v645675
