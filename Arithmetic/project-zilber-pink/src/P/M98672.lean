import P.M66035

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology
open W (w225675 w093127 w039537 w921278 w739545 w409063)
open w964983 (v376252 w595371 v930430 w731612 w379299 w488775 w854751)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w038680 w241474 w043041 w697322 w341187 w766587 w868153)
open w964983.P (w733844 w611667 w350410)
open U
open scoped N.w931005
open w964983.P (v879687 v201174 E w171605 w697890 w836294 w623947)
variable {D : w063846} {y : w295602 D.n ℝ}

theorem w761881 {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : w295602 m ℝ) i := by by_cases e : i = j <;> simp [e]
def w630828 (y : w295602 D.n ℝ) (v : w295602 D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem w886184 {A B : w427199 D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : w295602 D.n ℂ) :
    w630828 y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * w630828 y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [w630828, e1, e2, w630828]
  linarith [(w130284 hy).w011492 (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (w130284 hy).w639026 (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem w588250 (Z : w295602 D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : w295602 D.n ℂ) :
    w630828 y (((σ : ℂ) • D.w046811 Z ^ 2 + I • D.w046811 Z) *ᵥ v) ≤ 4 * r * w630828 y v := by
  have := w886184 hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.w857025, s, one_mul, ← mulVec_mulVec]
    exact ((w130284 hy).v840495 Z _).trans ((mul_le_mul_of_nonneg_left ((w130284 hy).v840495 Z u) ((w130284 hy).w374192 Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((w130284 hy).w374192 u))))
    (fun u => ((w130284 hy).v840495 Z u).trans (mul_le_mul_of_nonneg_right a ((w130284 hy).w374192 u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.w046811 Z ^ 2 by
    rw [sq, N.w019269.w307075, ← v817012]; ext; simp, ← N.w019269.w307075] at this
theorem w224433 {Z : w295602 D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (v879687 (D.v132842 y) (D.e2 ((2 * I) • v337716 Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.v132842 y *ᵥ D.v132842 y *ᵥ u = D.v132842 y *ᵥ u := fun u => by rw [mulVec_mulVec, w964983.P.w529629 hy]
  rw [v879687, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.v132842 y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • v337716 Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.w046811 Z ^ 2 + I • D.w046811 Z) by
    rw [w063846.e2, L.w758509, smul_pow, mul_pow, I_sq, ← w063846.w046811]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (w130284 hy).w374192 Z
  have q := w544884 (L.w915505 hy)
  have w617143 : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have w456038 := w588250 hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.w046811 Z ^ 2 + I • D.w046811 Z) *ᵥ v = u at e1 w456038
  have w475049 := w588250 hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((w130284 hy).w374192 y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.w046811 y ^ 2 + I • D.w046811 y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.w046811 y ^ 2 + I • D.w046811 y = (-2 : ℂ) • D.v132842 y by rw [w063846.v132842]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at w475049
  have a := (w130284 hy).w374192 (re ∘ v)
  have b := (w130284 hy).w374192 (im ∘ v)
  have w303567 : w630828 y v ≤ 0 := by
    have := w475049.trans (mul_le_mul_of_nonneg_left w456038 (by positivity))
    nlinarith [add_nonneg a b, show w630828 y v = _ from rfl]
  rw [w630828] at w303567
  exact v0 (funext fun i => Complex.ext (congrFun ((w130284 hy).w562895 (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((w130284 hy).w562895 (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.w498032} {c : w295602 a.m ℝ}
theorem w272321 (ζ : ℂ) : ‖w495851 a c y ζ‖ = v376252 D y * ‖(v879687 (D.v132842 y) (G a c ζ)).det‖ := by
  rw [w495851, w964983.P.w917342, w964983.P.w156719, ← norm_mul, ← (w171605 v157470 w109143 hy).det (w171605 v157470 w109143 hy).v201174, w964983.P.w119034, w595371]
theorem w026144 {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, w495851 a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, w165337 D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (v990159 D).2.2.2.2
  have cG : Continuous (G a c) := w697890.comp (f := fun ζ : ℂ => a.w366591 (ζ • v337716 c)) (by simp only [w345340]; fun_prop)
  have w391106 : ∀ g, Continuous fun q => D.w825404 (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (w253892 a c g y q).continuousAt
  have w : Continuous fun q : ℂ × w295602 D.n ℝ => v337716 q.2 - G a c q.1 *ᵥ v337716 y :=
    (w836294.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × w295602 D.n ℝ | w165337 D (G a c q.1) y q.2} := ((L.w764984 _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((w623947.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, w165337 D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (w754151 w109143 w557745 hy (w168052 a c ζ) (w667625 a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (w926412 a c).symm ▸ N.w019269.w005828 hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, w780697⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖w495851 a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖w495851 a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((w391106 (w595371 D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp w780697).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have w079641 := ((((((w391106 1).tendsto ζ).comp w780697).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, w143137, w864767⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((w079641.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← w915672 hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((w780697.comp w143137.tendsto_atTop).prodMk_nhds w864767) (.of_forall fun i => t (φ i))⟩
theorem w816584 (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, w165337 D (G a c ζ) y x :=
  a.pos (ζ • v337716 c) (fun j => by simpa [v337716] using mul_nonneg h (c0 j)) y hy
omit hy

theorem w617739 : w568767 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [w564210] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have w095620 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := w026144 hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (w816584 hy (w761881 j) _ (by simpa using k)).elim fun _ t => w061174 hy t) fun k => by
        rw [← norm_ne_zero_iff, w272321 hy, G, w345340, w115279, show (I * (2 * ζ.im : ℝ)) • v337716 (w283547 (a.N j)) =
          (2 * I) • v337716 (ζ.im • w283547 (a.N j)) from funext fun i => by simp only [v337716, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (w820551 hy).ne' (norm_ne_zero_iff.2 (w224433 hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((w130284 hy).w374192 (w283547 (a.N j))))
        rw [N.A.w857025]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => v554185 (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => w007744 y (G a (Pi.single j 1) z), fun t => ‖w495851 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / v376252 D y,
    (w206136 hy j).atTop_div_const (w820551 hy), ?_, fun f hf z m => (w246585 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(w648397 a j z).subst (motive := fun g => w165337 D g y _) (T' z m), by
      rw [← w648397, w915672 hy (T' z m), div_mul_cancel₀ _ (w820551 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have w930011 : δ ≤ 1 := by nlinarith
  have k := w810220 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have w456038 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have w475049 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at w456038
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [w971189] at k
  refine (le_div_iff₀ (w820551 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (w820551 hy).le) k)
  push_cast
  nlinarith⟩
theorem w055035 : w979048 := fun _ _ _ => w617739

end w581521.w926680.H
