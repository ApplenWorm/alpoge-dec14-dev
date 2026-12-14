import P.M42829
import P.M29533
import P.M29272
import P.M26085
import P.M86483
import P.M37443

set_option autoImplicit false
noncomputable section
namespace w837530.w945636
open Matrix Complex w581521 w175273 Filter
open w581521.w964983 (v376252 v930430)
open w581521.w964983.P (w733844 w902096)

theorem v952775 {ε J F A T G g C : ℝ} {j k : ℕ} (w271445 : j ≠ 0) (ε0 : 0 < ε) (w847787 : 0 ≤ J) (w586492 : 0 ≤ g) (w400965 : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have w314287 : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one w314287 n w271445) (pow_nonneg w314287 j) (by linarith))

theorem v762676 (x : w037870) (w321856 : w964983.v715206.w546966) {D : w063846} {M k b r : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (w894543 : 3 ∣ M) (w747348 : 1 ≤ b)
    (h : w240050.w053045 M k θ) : v821721.w380327 D θ (D.w499190 M) 1 k b 1 := by
  obtain ⟨⟨𝒯, w925231, one⟩, w450000, w357546, -, full⟩ := h
  have w109143 : ∀ γ ∈ D.w499190 M, w581521.w323984 D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, θ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k • θ y := fun γ u y v => funext fun i => (w357546 i).2 γ u y v
  obtain ⟨C₀, c, w779923, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, w450000, (one_mem (w902096 D)).1, fun i => (w925231.w499379 i).1⟩, fun δ u => ⟨w109143 δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, w379032, w511153, H⟩ := w321856 D M M0 w894543
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.w498032) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * v376252 D y ^ k)) w379032).2 fun a u => by
      obtain ⟨j, f, w271445, w511031, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(w902096 D).pow_mem w511031.1 k, fun γ g y v => by
        rw [Pi.pow_apply, w511031.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := w234091.w330145.w375114 p
      obtain ⟨R, hR⟩ := a.w115587.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.w115587.2 m
      have w575353 := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact v952775 w271445.ne' ε0 (norm_nonneg _) (w779923 y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((w779923 z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (w964983.Y.low x.aut a x.cone i hz tr) (w779923 z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := w511153 y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (w733844 x.cone (w109143 γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := w925231.model.w344779 y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, w747348, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => v568754.w558391.w013419 x.lv x.w348297 (v568754.v952775 x.lv x.cone x.w405855) M0 w925231 t (h := (θ · i) ^ m)
      ((v568754.w605533 D.X ℂ).pow_mem (w925231.w499379 i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end w837530.w945636
