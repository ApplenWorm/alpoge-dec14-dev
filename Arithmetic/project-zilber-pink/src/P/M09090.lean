import P.M64320
import P.M40111
import P.M77392
import P.M19028

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w329807
open Matrix Filter Topology Metric v805736.w418758
open w964983 (v930430 w731612)
open w964983.P (w893910 v834731 w963817 w099627 w733844 v207317)

theorem _root_.w399838.w891328.w626209.w881924 (cn : w731612) {D : w063846} (c : v783488.w122178 D) {M a k : ℕ} {Γ : Subgroup (w473129 D.n)} (le : Γ ≤ D.w499190 M)
    {h : w295602 D.n ℝ → ℂ} {C : ℝ} (hh : D.w750543 h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (w484959 : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    v568754.w488423 D Γ k h ∈ D.w414667 ∧ v568754.w403676 D Γ k (v568754.w488423 D Γ k h) := by
  have w942729 : Summable fun A : w427199 D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : w399838.w930260.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : w427199 D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := w909530 (fun (A : w427199 D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at w942729 w484959
  have la : ∀ γ : Γ, w323984 D.L D.y₀ γ.1 := fun γ => v783488.w851393.w206181 (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := w964983.P.w963821 (D := D) L.w764984
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖v089970 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (w942729.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (v207317 _) (v207317 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(w964983.v376252 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : v037641 D.X (fun γ : Γ => v089970 γ.1) (fun γ => D.w825404 (v930430 D γ.1)) (fun y => √(w964983.v376252 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => w893910 (la γ) u, fun y _ => v834731 y, fun γ δ y u => ⟨w963817 _ _ y,
      (congrArg (D.w825404 · y) (w099627 γ.1 δ.1)).trans ((w733844 cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (w733844 cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, v207317 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, w465394, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(w964983.v376252 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) w484959)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(w964983.v376252 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.w750543 (w964983.v276258 D γ.1 k h) := fun γ => w964983.P.w065635 (w964983.P.w736802 c (la γ) ⟨hh, C, a, b⟩).1
    (w964983.P.w006277 cn _).1 (fun y hy => (w733844 cn (la γ) hy).1) k
  have w236842 : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖w964983.v276258 D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ w964983.P.w350410)), fun y hy => by
      obtain ⟨w586492, g1, -, g2, -⟩ := g y hy
      have w456038 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (v207317 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (v207317 y)) m)))) w465394))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one w586492.le g1 two_ne_zero)) w586492.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left w456038 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(w964983.P.w555520 c ho (hu.mul_left _) w236842).1, fun γ i y hy => K.v008408 k ⟨γ, i⟩ hy⟩
end w581521.w926680.w329807

namespace w581521.w926680.J
open w964983 (v930430 w731612 w383603)
open w964983.P (w902096 w893910 v834731 w963817 v207317 w827375)

theorem _root_.w399838.w891328.w626209.w794125 (ch : N.w722121) (w109143 : N.w781405) (hc : Lie.w725101) (ce : Lie.w264051) (fr : Lie.w846000) (lv : F.w249175) (cn : w731612)
    (w130284 : v783488.w832119) (w097175 : v783488.v824674) (w541791 : w383603) (w321856 : w964983.v715206.w546966) (w419095 : w777587) (wz : w234091.w023450) (he : w177841) (w925231 : w006228) (dg : w714418) :
    w399838.w891328.w435188 := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := w624951.P.w854350 wt
  have h : ∀ j f, D.w387038 M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (w246104 w925231 p d h hy)
  obtain ⟨μ, hμ⟩ := w906098 c hc ce w097175 w925231 wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨w802905, w538570, w179563, w413218⟩ := w961761 c hy
  obtain ⟨G, g1, g2, w731638⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ w802905 w538570 w179563 w413218 (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.w387038 M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(w902096 D).sub_mem ((w902096 D).smul_mem (fs i).1 _)
      ((w902096 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := w609506 ch w109143 cn w541791 w321856 w419095 p d f
    exact w886602 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (v207317 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := w590036 c hy (v783488.w309628.w570589 c hc ce fr) g1
  obtain ⟨f1, f2⟩ := w399838.w891328.w626209.w881924 cn c le (w090223 c g1.1) hC (k := w)
    (le_trans (by gcongr) ((w399838.K.w294069 hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have w617143 : ∀ γ ∈ D.w499190 M, γ ≠ 1 → w733344 y c G (v089970 γ y) = 0 := fun γ i q => by
    have m' := w893910 (v783488.w851393.w206181 i) hy
    refine w731638 _ (w644568 c (f := 0) m').1 (fun z => q (congrArg Subtype.val (w964983.P.v456095 lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show v089970 γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(w644568 c m').2, show s (v089970 γ y) j = _ from (fs j).2 γ i y hy, show s (v089970 γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : v568754.w488423 D Γ w (w733344 y c G) y = w964983.v276258 D 1 w (w733344 y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (w617143 γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, w964983.v276258, v834731, show v930430 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, w827375 cn hy, one_pow, div_one, w733344, sub_self]
    exact g2
  · rw [← w963817, w617143 _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end w581521.w926680.J
