module
public import P.M44372
public import P.M50202
public import P.M48522
public import P.M42796
public import P.M50639
public import P.M42363
public import P.M07717

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.v088177

set_option maxHeartbeats 800000 in
open w883580.w115451 in
theorem w190454 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : w127755 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (g : w566519) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.w911064 κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → w755899 κ ω m ℓ S wd (2 * m) q →
      w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (v117186 (2 ^ h) a (w698318 m k wd r μ i / w039292 (w592532 m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := w397862 L hR
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd r w637722 hr w886819
  have w907243 := w637722.1
  have hreg := w637722.w219248
  have w202966 := w907243.w219248
  have w088852 : (100 : ℝ) ≤ S := w202966.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w829658 : (10 : ℝ) ^ 6 ≤ m := w907243.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have hm0 : (0 : ℝ) < m := by linarith
  have w351207 : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans w907243.w414919
  have w949088 : (m : ℝ) ≤ S := by simpa using w351207 1 (by omega)
  have hℓ : (200 : ℝ) ≤ ℓ := w907243.w378657
  have w496657 : Real.log m ≤ ℓ := (Real.log_le_log hm0 w949088).trans w907243.w769409
  have w321437 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have w756847 : (200 * ℓ) ^ (c + 50) ≤ m := w907243.w182705
  have w364097 : ℓ ≤ m := by
    have : 200 * ℓ ≤ (200 * ℓ) ^ (c + 50) := by
      simpa using pow_le_pow_right₀ w321437 (show 1 ≤ c + 50 by omega)
    linarith
  have w271826 : ℓ ^ (c + 3) ≤ m := by
    have h1 : ℓ ^ (c + 3) ≤ (200 * ℓ) ^ (c + 3) := pow_le_pow_left₀ (by linarith) (by linarith) _
    exact h1.trans ((pow_le_pow_right₀ w321437 (by omega)).trans w756847)
  have w921813 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ w321437 (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have w960874 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul w271826 w364097 (by linarith) (by linarith)
  have w699330 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have w578897 : (1 : ℝ) ≤ k := w699330.trans w907243.w354613
  have w827834 : 1 ≤ k := by exact_mod_cast w578897
  have w532320 : (0 : ℝ) < k := by linarith
  have w940987 : (1 : ℝ) ≤ k * S := by nlinarith
  have w095346 : g.β ≤ g.w274817 Lp := by
    unfold w566519.w274817 w566519.w400052
    have h1 : 1 ≤ Real.exp (Lp * g.η) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
    have := g.w751549
    nlinarith
  have w273633 : 0 < g.w274817 Lp := lt_of_lt_of_le g.w751549 w095346
  have w978962 : g.β ≤ wd := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * (c + 50) + 2) := one_le_pow₀ hm1
    have h2 := w907243.w622578
    nlinarith
  have w268191 : (k : ℝ) * ((k : ℝ) * S) ^ (c + 50) ≤ wd := w907243.w791892.trans w978962
  have w774650 : (1 : ℝ) ≤ ((k : ℝ) * S) ^ (c + 50) := one_le_pow₀ w940987
  have w438126 : ((k : ℝ) * S) ^ (c + 50) ≤ wd := by nlinarith
  have w854365 : S ^ (c + 50) ≤ wd :=
    (pow_le_pow_left₀ hS0.le (by nlinarith) _).trans w438126
  have w655779 : (1 : ℝ) ≤ wd := w699330.trans w854365
  have w807260 : (0 : ℝ) < wd := by linarith
  have w813126 : 4 * S ^ 47 ≤ wd := by
    have h1 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
    have h2 : S ^ 50 = S ^ 3 * S ^ 47 := by ring
    have h3 : (4 : ℝ) ≤ S ^ 3 := (by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) w088852 3)
    have h4 : (0 : ℝ) ≤ S ^ 47 := by positivity
    nlinarith
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S := by
    have h1 : ((m : ℝ) ^ 4) ^ 2 ≤ S := by rw [← pow_mul]; exact w351207 8 (by omega)
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have w078760 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hm1 (by omega)
  have w304552 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have w794439 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have w094399 : (m : ℝ) ^ 2 ≤ S := w351207 2 (by omega)
  have w217237 : (m : ℝ) ^ 4 ≤ S := w351207 4 (by omega)

  have w010422 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := w907243.w349825
  have hh := w932095 hm1 w010422 w496657
  have w844297 : (h : ℝ) ≤ 14 * m := by linarith
  have w671926 : (0 : ℝ) < 2 ^ h := by positivity
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  haveI : NeZero q₁ := ⟨Nat.mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (by omega))⟩
  have w443167 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by exact_mod_cast hceil
  have w668968 : (q₁ : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by rw [hq₁]; push_cast; ring
  have w121573 : (q : ℝ) ≤ q₁ := by
    rw [w668968]; exact le_mul_of_one_le_right w190203.le (one_le_pow₀ w443167)
  have w142431 : Real.log q ≤ m * ℓ ^ 2 := w886819.2
  have w846386 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ := by
    have h1 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    have := w907243.w769409
    push_cast at h2
    linarith
  have w987620 : 0 ≤ Real.log (⌈S ^ 20⌉₊ : ℝ) := Real.log_nonneg w443167
  have w360148 : Real.log q₁ ≤ 2 * m * ℓ ^ 2 := by
    rw [w668968, Real.log_mul w190203.ne' (by positivity), Real.log_pow]
    have h1 : ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) := by
      push_cast
      linarith [mul_le_mul hh w846386 w987620 (by linarith : (0 : ℝ) ≤ 2 + 12 * ℓ)]
    have h2 : 2 * (2 + 12 * ℓ) * (1 + 20 * ℓ) ≤ m * ℓ ^ 2 := by
      have : (10 : ℝ) ^ 6 * ℓ ^ 2 ≤ m * ℓ ^ 2 := mul_le_mul_of_nonneg_right w829658 (sq_nonneg _)
      nlinarith
    linarith
  have w788689 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) w364097 2
  have w387430 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz3 : 2 * m * ℓ ^ 2 ≤ 2 * (m : ℝ) ^ 3 := by
    calc 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left w788689 (by positivity)
      _ = 2 * (m : ℝ) ^ 3 := by ring
  have w055033 : 2 * m * ℓ ^ 2 ≤ Real.sqrt S := hz3.trans (w387430.trans hsq)
  have w577619 : 2 * m * ℓ ^ 2 ≤ S := hz3.trans (w387430.trans w217237)
  have w411019 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  have w439726 : (1 : ℝ) ≤ m * ℓ ^ 2 := by simpa using mul_le_mul hm1 w411019 zero_le_one (by linarith)
  have w922698 : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by linarith
  have w970004 : m * ℓ ^ 2 ≤ S := by linarith
  have w166534 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) w655779
  have w284504 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    calc 4 * S = 4 * 1 * S := by ring
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by gcongr
  have w035229 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by linarith
  have hX1 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := by
    have h2 : (4 * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) w284504 _
    have h3 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) :=
      pow_le_pow_right₀ w035229 (by omega)
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have w437185 : (1 : ℝ) ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := one_le_pow₀ w035229
  have w158248 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ (2 * m) * S ^ 20 ≤ q := fun P hP => by
    have h1 := w886819.1 P hP
    have h2 : (0 : ℝ) ≤ (P : ℝ) ^ (2 * m) := by positivity
    calc 4 * (P : ℝ) ^ (2 * m) * S ^ 20 = (P : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 50) := mul_le_mul_of_nonneg_left hX1 h2
      _ ≤ q := h1
  have w016899 : (Fintype.card w.D : ℝ) ≤ ℓ := w.w284840.trans w637722.2.2
  have w881253 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have w726958 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_natCast_nonneg q₁
  have w141917 : ℓ * (m * ℓ ^ 2) ≤ (m : ℝ) ^ 4 := by
    have h1 := mul_le_mul w364097 (mul_le_mul_of_nonneg_left w788689 hm0.le) (by positivity) hm0.le
    nlinarith
  have w254277 : 2 * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
    calc 2 * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 5 := by ring
  have w806321 : (m : ℝ) ^ 5 ≤ S := w351207 5 (by omega)
  have w877104 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul w016899 w142431 w881253 (by linarith)).trans (w141917.trans w217237)
  have w944842 : (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S := by
    have h1 := mul_le_mul w016899 w360148 w726958 (by linarith)
    linarith
  have w735668 : w.w323743 ω S (2 * m) (fun _ : Fin (2 ^ h) => q) := fun _ => ⟨w877104, w158248⟩
  have w716695 : w.w323743 ω S (2 * m) (fun _ : Unit => q₁) :=
    fun _ => ⟨w944842, fun P hP => (w158248 P hP).trans w121573⟩
  have w722820 : (1 : ℝ) ≤ Y := w437185.trans w907243.w024252
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.w654244]; norm_num)
  have w146394 : Real.log Y ≤ ℓ := by
    have h1 := (w907243.thin P₀ hP₀).1
    have h2 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h1.le
    exact (Real.log_le_log (by linarith) h2).trans (w907243.w278835 P₀ hP₀)
  have w223238 : w.w183439 ω Y (S ^ c)⁻¹ :=
    w178017.w183439.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) w637722.2.1
  have w619193 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w940987 (by omega : c ≤ c + 50)) w532320.le).trans w268191
  have w244274 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y := (pow_le_pow_right₀ w035229 (by omega)).trans w907243.w024252
  have hper := fun B hB => w612001 (Y := Y) (c := c) (k := k) (G := G) (r := r) (B := B) w829658 hr w655779 hℓ w496657
    w364097 w271826 hB hsq w217237 hS1 w532320 w619193 w244274 w907243.w014980
  have w292249 : ∀ B : ℕ, (((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) =
      Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B := fun B =>
    Real.coe_toNNReal _ (w339654 B)
  obtain ⟨hs1, w344415⟩ := w152742 w829658 hr w807260 hℓ w496657
  have hcard : ((Finset.Icc 2 (w592532 m)).card : ℝ) ≤ m := by
    have : (Finset.Icc 2 (w592532 m)).card ≤ m := by rw [Nat.card_Icc]; unfold w592532; omega
    exact_mod_cast this
  have w574867 : 910 * ℓ * m ≤ S := by
    have h1 := mul_le_mul_of_nonneg_right w364097 hm0.le
    have h2 := mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))
    linarith
  have w401818 : ∑ B ∈ Finset.Icc 2 (w592532 m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) * (w492865 B : ℝ) ≤ S := by
    simp only [w292249]; linarith
  have w991037 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg (by linarith) c
  have w971312 : ∑ B ∈ Finset.Icc 2 (w592532 m),
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) *
        ((w492865 B : ℝ) * w615563 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) =
      (∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
        (w492865 B : ℝ) * w615563 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) := by
    simp only [w292249]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have w224057 : (∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B *
        (w492865 B : ℝ) * w615563 m wd r B) * (2 * m * ℓ ^ 2 * ℓ ^ c) ≤ 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    have w100591 : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c := mul_nonneg (by positivity) w991037
    calc _ ≤ (6000 * ℓ ^ 2 * m * wd) * (2 * m * ℓ ^ 2 * ℓ ^ c) := mul_le_mul_of_nonneg_right hs1 w100591
      _ = 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by ring
  have w743664 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have s1 := mul_le_mul_of_nonneg_left w960874 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd)
    have hB : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 := by
      have := mul_le_mul (show (100 : ℝ) ≤ (m : ℝ) ^ 4 by linarith) (one_le_pow₀ w655779 : (1 : ℝ) ≤ wd ^ 3)
        (by norm_num) (by positivity)
      linarith
    have s2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)
    have e1 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * ((m : ℝ) ^ 4 * wd * ((m : ℝ) ^ 4 * wd ^ 3)) := by ring
    have e2 : 12000 * (m : ℝ) ^ 2 * wd * (m : ℝ) ^ 2 = 12000 * ((m : ℝ) ^ 4 * wd) := by ring
    have hG := w907243.w014980
    have w966046 : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd := by positivity
    linarith
  have w789912 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ (c + 50) / 2 := by
    have := mul_le_mul_of_nonneg_left w921813 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)
    linarith
  have he₀ : ∑ B ∈ Finset.Icc 2 (w592532 m),
      ((((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (w492865 B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [w292249]
    have hsplit : ∑ B ∈ Finset.Icc 2 (w592532 m), (Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) *
        w478834 B * (10 * (w492865 B : ℝ) / S) + 1 / S) = (10 / S) * ∑ B ∈ Finset.Icc 2 (w592532 m),
        Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B * (w492865 B : ℝ) +
        ((Finset.Icc 2 (w592532 m)).card : ℝ) * (1 / S) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have e1 : 10 / S * (∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) *
        w478834 B * (w492865 B : ℝ)) + ((Finset.Icc 2 (w592532 m)).card : ℝ) * (1 / S) + 1 / S =
        (10 * (∑ B ∈ Finset.Icc 2 (w592532 m), Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) *
        w478834 B * (w492865 B : ℝ)) + ((Finset.Icc 2 (w592532 m)).card : ℝ) + 1) / S := by ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hS0.le
    have h1 := mul_le_mul_of_nonneg_right w364097 hm0.le
    linarith
  have w679909 : ((2 * m : ℕ) : ℝ) ≤ Real.sqrt S := by push_cast; linarith
  have w348212 : w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (w592532 m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal •
          w883580.v872073 (w883580.w063852 k (w615563 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (w492865 B)) β (fun _ => q₁)
      (∑ B ∈ Finset.Icc 2 (w592532 m),
        (((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) *
          ((w492865 B : ℝ) * w615563 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) + S ^ 30)
      (∑ B ∈ Finset.Icc 2 (w592532 m),
        ((((Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal : ℝ≥0) : ℝ) *
          (10 * (w492865 B : ℝ) / S) + 1 / S) + 1 / S) :=
    hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q₁ (Finset.Icc 2 (w592532 m)) (fun B => w615563 m wd r B)
      (fun B => B + 5) w492865 (fun B => (Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal)
      hreg w637722.2.2 w223238 (by linarith) w907243.w769409 w907243.w911401 w146394 w679909
      ((pow_le_pow_right₀ hS1 (by omega)).trans w907243.w354613) w716695 w922698 w360148 w055033 (hcard.trans w949088) hper w401818
      (by rw [w971312]; have : (0 : ℝ) < S ^ 50 := by positivity
          linarith [w202966.2.1])
  have w990265 : (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ Finset.Icc 2 (w592532 m),
        (Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) * w478834 B).toNNReal •
          w883580.v872073 (w883580.w063852 k (w615563 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (w492865 B)) =
      fun (_ : Nat.Primes) (_ : Unit) => fun i μ => (w698318 m k wd r μ i).toNNReal := by
    funext P u i μ
    apply NNReal.coe_injective
    rw [w614671 (m := m) (k := k) (wd := wd) (r := r) i μ,
      Real.coe_toNNReal _ (w685803 m k wd r μ i)]
  rw [w990265] at w348212
  have w633831 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ (c + 50) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ w321437)
  exact w883580.Field.v690086.w115451.w727435 hreg w829658 w827834 w807260 hr0 hq₁ w735668 w716695 w010422 w844297 (w351207 50 (by omega))
    (by rw [w971312]) (w224057.trans w789912) (w224057.trans w743664) w813126 w633831 he₀ w348212

end w883580.Field.v690086
