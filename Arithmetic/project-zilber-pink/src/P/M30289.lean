import P.M06423
import P.M06464
import P.M26085
import P.M13423
import P.M79434

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.A
open Matrix Complex w581521.L
open W (w945785 w997872)
open w964983 (w379299 v376252 w595371 w731612)
open w964983.P (v201174 v879687 E w350410 w744003 w088943)
open Z.w384949 (w810415 w310978 w731153 w104969 w562004 w568519)

section
variable {n : ℕ} {L L' : w148367 n} {g g' : w427199 n ℝ} {a a' x : w295602 n ℝ} {m : a ∈ w715738 L} {m' : a' ∈ w715738 L'}
structure Is (L L' : w148367 n) (g g' : w427199 n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.v153197 (x : w295602 n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : w295602 n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : w148367 n} {k k' : w427199 n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.v202846 (h : g *ᵥ a ∈ v202846 L' a') (m : a ∈ w715738 L) (k : x ∈ v202846 L a) : g *ᵥ x ∈ v202846 L' a' := by
  rw [w581521.v202846, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact w008870 i.e' i.symm.h ((i.v153197 z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.v037707 (h : g *ᵥ a ∈ w581521.v202846 L' a') (m : a ∈ w715738 L) (m' : a' ∈ w715738 L') : g' *ᵥ a' ∈ w581521.v202846 L a :=
  i.symm.v202846 (a := g *ᵥ a) (by rw [i.v153197]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.w825663 : gᵀ * w825663 L' ℝ * g = w825663 L ℝ := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.w770535 (y v : w295602 n ℝ) : w770535 ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = w770535 ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold w926680.w770535 w063846.w569409
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.w825663]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.w382967 : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.w391106 : w427199 n ℂ →ₐ[ℂ] w427199 n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.w382967]
  map_mul' M N := by simp only [mul_assoc, w964983.P.w433438 i.symm.w382967, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.w382967]
lemma Is.w343873 (M : w427199 n ℂ) : i.w391106 M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.w808595 (M : w427199 n ℂ) (v : w295602 n ℂ) : i.w391106 M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.w343873, mul_assoc, i.symm.w382967, mul_one]
lemma Is.w243230 (M : w427199 n ℂ) : (i.w391106 M).det = M.det := by
  rw [i.w343873, det_mul_comm, ← mul_assoc, i.symm.w382967, one_mul]
lemma Is.w261230 (M : w427199 n ℂ) : (i.w391106 M)⁻¹ = i.w391106 M⁻¹ := by
  rw [i.w343873, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.w382967, inv_eq_left_inv i.w382967, i.w343873, mul_assoc]
lemma Is.w881288 (h : w427199 n ℝ) : (g * h * g').map ofReal = i.w391106 (h.map ofReal) := by
  rw [i.w343873]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.v654344 (Z : w295602 n ℂ) : w581521.ad L' ℂ (g.map ofReal *ᵥ Z) = i.w391106 (w581521.ad L ℂ Z) := by
  have r : ∀ x, w581521.ad L' ℂ (g.map ofReal *ᵥ v337716 x) = i.w391106 (w581521.ad L ℂ (v337716 x)) := fun x => by
    rw [← w801708, w108612, w108612, i.ad, i.w881288]
  rw [show Z = v337716 (fun j => (Z j).re) + I • v337716 fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, r, r,
    map_add, map_smul]
lemma Is.pm (y : w295602 n ℝ) : w063846.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.w391106 (w063846.pm ⟨n, L, a, m⟩ y) := by
  simp only [w063846.pm, w063846.w046811, w801708, i.v654344, map_smul, map_sub, map_pow]
lemma Is.v132842 (y : w295602 n ℝ) : w063846.v132842 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.w391106 (w063846.v132842 ⟨n, L, a, m⟩ y) := by
  simp only [w063846.v132842, w063846.w046811, w801708, i.v654344, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : w295602 n ℂ) : w063846.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.w391106 (w063846.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [w063846.e2, i.v654344, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : w295602 n ℝ) : w063846.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ w063846.co ⟨n, L, a, m⟩ y x := by
  unfold w063846.co
  rw [i.pm (m := m), i.pm (m := m), w801708, i.w808595, ← map_one i.w391106, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.w261230, i.w808595, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.w825404 (M : w427199 n ℂ) (x : w295602 n ℝ) : w063846.w825404 ⟨n, L', a', m'⟩ (i.w391106 M) (g *ᵥ x) = w063846.w825404 ⟨n, L, a, m⟩ M x := by
  subst b
  unfold w063846.w825404
  rw [i.co (m := m), i.e2 (m := m), i.v132842 (m := m), ← map_one i.w391106, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.w243230,
    map_one]
lemma Is.w595371 (y : w295602 n ℝ) : w595371 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.w391106 (w595371 ⟨n, L, a, m⟩ y) := by
  subst b
  unfold w964983.w595371
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => w063846.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.w499379 {f : w295602 n ℝ → ℂ} (h : w063846.w750543 ⟨n, L', a', m'⟩ f) : w063846.w750543 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.v202846 (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : w063846} {g g' : w427199 D.n ℝ} {x y : w295602 D.n ℝ} {f : w295602 D.n ℝ → ℂ}
lemma w586945 (a : w379299 D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma w238612 (w130284 : v783488.w832119) (a : w379299 D g) (h : D.w750543 f) : D.w750543 fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := w130284 D
  rw [w964983.P.w733708 c] at h ⊢
  have k := fun v w573381 => c.bij.2 _ (a.2 _ (c.bij.1 v w573381).1)
  exact (h.comp (fun v w573381 => (Z.w384949.w068416 c a w573381).differentiableAt.differentiableWithinAt) fun v w573381 => (k v w573381).1).congr
    fun v w573381 => congrArg f (k v w573381).2.1.symm
lemma w553165 (M : w427199 D.n ℂ) : v201174 D (v201174 D M) = M := by
  have k : (w825663 D.L ℂ)ᴴ = w825663 D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun w804354 i) j)
  simp only [v201174, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ w964983.P.w450018, mul_one, nonsing_inv_mul_cancel_left _ _ w964983.P.w450018]
lemma w866534 (M : w427199 D.n ℂ) (x y : w295602 D.n ℝ) : D.w825404 (v201174 D (E D y) * v201174 D M) x = star (D.w825404 (v201174 D (E D x) * M) y) := by
  have d : ∀ M, (v201174 D M).det = star M.det := fun M => by
    rw [v201174, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ w964983.P.w450018, mul_one, det_conjTranspose]
  rw [w964983.P.w917342, w964983.P.w917342, ← d]
  simp only [v879687, sub_eq_add_neg, w964983.P.w423351, w964983.P.w288762, w964983.P.w149473, w964983.P.w647321, w964983.P.w985876, mul_assoc, w553165]
lemma w564807 (y : w295602 D.n ℝ) : w595371 D y = v201174 D (E D y) := (w964983.P.w119034 _).symm
lemma w584031 (x y : w295602 D.n ℝ) : D.w825404 (w595371 D y) x = star (D.w825404 (w595371 D x) y) := by
  simpa only [w964983.P.w647321, mul_one, w564807] using w866534 1 x y
lemma w129199 (a : w379299 D g) (hx : x ∈ D.X) (M : w427199 D.n ℂ) : D.w825404 (M * g.map ofReal) x = D.w825404 M (g *ᵥ x) * w917840 D g x :=
  w964983.P.w984706 w172982 w337615 hx (w731153 a.1) (w104969 a hx) M
lemma w660198 (a : w379299 D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.w825404 (w595371 D (g *ᵥ y)) (g *ᵥ x) * w917840 D g x * star (w917840 D g y) = D.w825404 (w595371 D y) x := by
  have e : v201174 D (g.map ofReal) * g.map ofReal = 1 := by
    rw [v201174, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.w019269.w617032 (w731153 a.1), nonsing_inv_mul _ w964983.P.w450018]
  rw [← mul_one (w595371 D y), ← e, ← mul_assoc, w129199 a hx, w564807 y, w866534, w129199 a hy, ← w564807, star_mul', ← w584031, mul_right_comm]
lemma w594646 (cn : w731612) (hx : x ∈ D.X) : D.w825404 (w595371 D D.y₀) x = 1 := by
  rw [w595371, w964983.Y.w598952, star_zero, neg_zero, w964983.Y.w043041, w964983.P.w827375 cn hx]
lemma w900572 (a : w379299 D g) (hx : x ∈ D.X) : ‖w917840 D g x‖ ^ 2 * v376252 D (g *ᵥ x) = v376252 D x := by
  rw [w964983.v376252, w964983.v376252, ← w660198 a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma w790402 {n : ℕ} {M : w427199 n ℂ} {v : w295602 n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end w581521.w926680.A
