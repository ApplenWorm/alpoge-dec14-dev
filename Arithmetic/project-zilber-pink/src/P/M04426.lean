import P.M31693
import P.M58716

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.v999912.w615762
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem w755781 {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : v921748 R S f g) : v921748 R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem w215295 (h : v921748 R S f g) (e : ∀ x ∈ S, g' x = g x) : v921748 R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem w558340 (c : ℂ) : v921748 R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem w736980 (i : Fin m) (c : ℂ) (h : v921748 R S f g) : v921748 (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem w261002 (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, v921748 R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : w417231 R S f := by
  have w464246 : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨w464246, fun i j => w215295 ((h i).2 j) fun x hx => by rw [fderiv_apply (w464246 x hx).differentiableAt]; rfl⟩
end

theorem w341602 (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem w713010 (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (w341602 i z)).cexp'
theorem w554751 (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem w762045 (z : V a) : AnalyticAt ℂ w221971 z := AnalyticAt.pi fun i => w713010 _ i z
theorem w585982 (z : V a) (j : Fin a) : fderiv ℂ w221971 z (Pi.single j 1) = (2 * π * I * w221971 z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (w762045 z).differentiableAt i) _).symm.trans ((w554751 _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [w221971]
  · simp [h]
theorem w816930 (z : V a) (j : Fin a) : (w221971 z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, w221971]
theorem w048438 (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem w217670 {z : V a} (h : z ∈ w229600 (3 / 4) a) : w221971 z ∈ w544874 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [w221971, w048438]
  have w911673 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem w738366 {z : V a} (h : z ∈ w720778 a) : z ∈ w229600 (3 / 4) a := fun j => by linarith [(h j).2]

def w857780 (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (w221971 z)) (w221971 z)) (Fin.append (fun j => (w221971 z j)⁻¹) z)

section
variable {f : V a → V m}
theorem w463268 {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (w221971 z) i) (h2 : ∀ j, P (w221971 · j)) (h3 : ∀ j, P fun z => (w221971 z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (w857780 f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [w857780, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem w659822 (z : V a) (i : Fin m) : w857780 f z ((i.castAdd a).castAdd _) = f (w221971 z) i := by simp only [w857780, Fin.append_left]
theorem w998714 (z : V a) (j : Fin a) : w857780 f z ((j.natAdd m).castAdd _) = w221971 z j := by simp only [w857780, Fin.append_left, Fin.append_right]
theorem w750840 (z : V a) (j : Fin a) : w857780 f z ((j.castAdd a).natAdd _) = (w221971 z j)⁻¹ := by simp only [w857780, Fin.append_left, Fin.append_right]
theorem w431724 (z : V a) (j : Fin a) : w857780 f z ((j.natAdd a).natAdd _) = z j := by simp only [w857780, Fin.append_right]

theorem w838795 (h : w417231 R (w544874 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (w857780 f · i) (w229600 (3 / 4) a) ∧
    ∀ j, v921748 (R + 1) (w229600 (3 / 4) a) (w857780 f) fun x => fderiv ℂ (w857780 f · i) x (Pi.single j 1) := by
  refine (w463268 (P := fun g => AnalyticOnNhd ℂ g (w229600 (3 / 4) a) ∧
    ∀ j, v921748 (R + 1) (w229600 (3 / 4) a) (w857780 f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => w713010 _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => w341602 i z, fun j => ?_⟩)
  · exact (w341602 i _).comp ((h.1 _ (w217670 hz)).comp (w762045 z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine w215295 (w736980 ((j.natAdd m).castAdd _) (2 * π * I) (w755781 (f := fun z => f (w221971 z)) _ w659822 le_rfl
      ⟨P, h1, fun z hz => h2 _ (w217670 hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (w217670 hz)).differentiableAt
    have e := (w762045 z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, w998714]
    simp [w585982]
  · exact w215295 (w736980 ((i.natAdd m).castAdd _) _ (w558340 1)) fun z _ => by rw [w998714]; exact w554751 _ i z _
  · simp only [w816930]
    exact ⟨fun z _ => w713010 _ i z, fun j => w215295 (w736980 ((i.castAdd a).natAdd _) _ (w558340 1)) fun z _ => by
      rw [w750840, w816930]; exact w554751 _ i z _⟩
  · exact w215295 (w558340 ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem w288637 (h : w417231 R (w544874 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (w221971 z) i) (w229600 (3 / 4) a) ∧
    ∀ j, v921748 (R + 1) (w229600 (3 / 4) a) (w857780 f) fun x => fderiv ℂ (fun z => f (w221971 z) i) x (Pi.single j 1) := by
  simpa only [w659822] using w838795 h ((i.castAdd a).castAdd _)

theorem w099238 (j : Fin a) : v921748 (R + 1) S (w857780 f) (· j) ∧ v921748 (R + 1) S (w857780 f) (w221971 · j) ∧ v921748 (R + 1) S (w857780 f) fun z => (w221971 z j)⁻¹ :=
  ⟨w215295 (w736980 ((j.natAdd a).natAdd _) 1 (w558340 1)) fun z _ => by rw [w431724, one_mul, mul_one],
    w215295 (w736980 ((j.natAdd m).castAdd _) 1 (w558340 1)) fun z _ => by rw [w998714, one_mul, mul_one],
    w215295 (w736980 ((j.castAdd a).natAdd _) 1 (w558340 1)) fun z _ => by rw [w750840, one_mul, mul_one]⟩

theorem w118660 {G : V a → w290106 n q} (h : w911996 R (fun z => Fin.append (f (w221971 z)) (w221971 z)) G) : w911996 (R + 1) (w857780 f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => w755781 (Fin.castAdd _) (fun z i => by simp only [w857780, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem w354265 {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : v921748 R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (w341602 i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem w113056 (η : ℝ) : IsOpen (w229600 η a) := by
  rw [w229600, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem w658740 {G : V a → w290106 n q} {G' : V a → w290106 q n} {T : Fin a → w892880 n} (h : v974137 R G G' T) (hR : R ≤ R') : v974137 R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.w464246,
    fun j => ⟨(h.w317477 j).1, (h.w317477 j).2.1, fun i k => ((h.w317477 j).2.2 i k).trans r⟩, h.w443008, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.w779923 z hz hr i k).1.trans this, (h.w779923 z hz hr i k).2.trans this⟩

theorem w362200 {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ w720778 a, eval (w221971 z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [w048438, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem w391711 {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : w417379 ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem w826840 {c : w892880 n} (h : ∀ i k, ‖(c - 1 : w892880 n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [w573381] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : w892880 n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : w892880 n) i l), show ‖(c - 1 : w892880 n) i l‖ = ‖c i l - (1 : w892880 n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem v037707 {G : w290106 n q} {B : w290106 q n} {κ : w892880 n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem w560602 {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end w399838.v999912.w615762

namespace w399838.v999912.w615762
open Complex Matrix Finset
open w299695 (w476770 w548221 w818587 w485600 w929030)
open w299695.w061498 hiding w221971 w362200
open w920401 (w523590 W w451596 v887503)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (w523590 J)} {z : (J → ℝ) → V a}

structure w053045 (L : List (w523590 J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  w853816 : w451596 d L
  w464246 : ContDiff ℝ ω z
  w510753 : Set.range z = w720778 a
  w : ∀ j, w476770 L d (z · j) ∧ (w476770 L d fun t => w221971 (z t) j) ∧ (w476770 L d fun t => (w221971 (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem w053045.w279451 (h : w053045 L z b) (t : J → ℝ) : z t ∈ w720778 a := h.w510753 ▸ Set.mem_range_self t
theorem w053045.up (h : w053045 L z b) {L' : List (w523590 J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : w451596 d L') : w053045 L' z d :=
  ⟨hn, h.w464246, h.w510753, fun j => ⟨w927711 (w789916 hL (h.w j).1) hd, w927711 (w789916 hL (h.w j).2.1) hd, w927711 (w789916 hL (h.w j).2.2.1) hd,
    w920401.A.up hd (w920401.A.v121055 hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem w820048 (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(w247764 hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem w694113 {w : V a} (h : w ∈ w720778 a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem w229885 (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ w720778 a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := w195244 (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := w694113 hz k
  have w465394 := Real.exp_pos (-π * (z t k).im)
  rw [w519081 d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos w465394,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have w575353 := mul_nonneg w465394.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 w465394.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg w575353 (sub_nonneg.2 Real.two_le_pi)]

theorem w257967 (w055909 : w299695.w844193) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, w476770 L b fun t => F (z t) i) (hg : v921748 R S F g) : w476770 L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (w055909 _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem w586911 (adj : w299695.w243231) (w055909 : w299695.w844193) (h : w053045 L z b) (hK : w548221 L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : w417231 R (w544874 1000 a) f) (hA : ∀ i, w822690 ζ R (w544874 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, w476770 L' b fun t => w857780 f (z t) i) ∧ w451596 (3 * (b * b)) L' ∧ w548221 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, w560602⟩ := (w055909 _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (w221971 (z t)) i
  have tb := fun t => w738366 (h.w279451 t)
  have w464246 : ∀ i, ContDiff ℝ ω fun t => f (w221971 (z t)) i := fun i => w701264 (fun t => (w288637 hN i).1 _ (tb t)) h.w464246
  have w747348 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → w929030 J, (∀ k, w476770 L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (w221971 (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (w221971 (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, w080042⟩, w773159⟩ := v010477 p0 ((w391711 p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine v709014 (P := fun g => w476770 L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨w936598 c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (w221971 (z t)) (r k))
      (fun k => ⟨w927711 ((w055909 _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        w701264 (f := fun w => MvPolynomial.eval (w221971 w) (r k)) (fun t => w354265 isOpen_univ (fun w _ => w762045 w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.w464246⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => w080042 (w362200 ?_)⟩
    · rw [w773159]
      exact p2 _ (w217670 (tb t))
    · rw [← h.w510753]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q w087246 w105579 w358612 using Q
  have w239205 : ∀ i, w476770 L' b fun t => w857780 f (z t) i := w463268 (P := fun g => w476770 L' b fun t => g (z t)) (fun i => w927711 (a3 i) (by omega))
    (fun j => w789916 a2 (h.w j).2.1) (fun j => w789916 a2 (h.w j).2.2.1) fun j => w789916 a2 (h.w j).1
  refine ⟨L', a2, w239205, w560602 (w080211 h.w853816 (by omega)) fun i => ⟨fun _ => (w464246 i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.w853816 u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (w464246 i).of_le le_top) (fun i k => (w087246 i k).1) w105579 (fun i => w308310 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (w087246 i _).2).mul ((w464246 i).pow k)) (w358612 i)) a1⟩
  rw [show w485600 j (fun t => f (w221971 (z t)) i) = _ from funext fun t => w820048 h.w464246 ((w288637 hN i).1 _ (tb t)).differentiableAt _]
  exact w128497 _ fun k => w927711 (w954601 (w789916 a2 ((w347708 w055909 (h.w k).1 h.w853816).2 j))
    (w257967 w055909 tb hR w239205 ((w288637 hN i).2 k))) (by omega)

theorem w651658 (adj : w299695.w243231) (lin : w299695.w013658) (w055909 : w299695.w844193) {L₀ : List (w523590 J)} (h : w053045 L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → w290106 n q} {β : V a → w290106 q n} {κ : w892880 n} {R : ℕ}
    (hR : R ≤ b) (w417289 : AnalyticOnNhd ℂ F (w229600 (3 / 4) a)) (w950745 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (w229600 (3 / 4) a)) (hS : w911996 R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, v921748 R (w229600 (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : w892880 q) i k)
    (hβ : ∀ i k, v921748 b (w229600 (3 / 4) a) F (β · i k)) (w236842 : ∀ z ∈ w720778 a, ∀ i k, ‖(G z * β z - 1 : w892880 n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : w892880 n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (w079641 : ∀ i, w476770 L b fun t => F (z t) i) (w166225 : w451596 (3 * (b * b)) L) (w285968 : w548221 L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, w476770 L' B fun t => G (z t) i k) ∧ w451596 B L' ∧ w548221 L' (c + 6) B := by
  have tb := fun t => w738366 (h.w279451 t)
  have w747348 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have w583709 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have w462446 : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => w826840 fun i k => (w236842 _ (h.w279451 t) i k).1
  have w601501 := fun t => v037707 hκ (n1 t).1
  have w719023 : ∀ i k, w476770 L (b * b) fun t => β (z t) i k := fun i k => w257967 w055909 tb le_rfl w079641 (hβ i k)
  have w247127 := w284301 (P := fun t => (β (z t))ᵀ) (fun i k => w719023 k i) fun i k => w257967 w055909 tb hR w079641 (hΓ i k)
  have w187560 := w284301 w247127 w719023
  obtain ⟨L₂, s1, s2, w624511, w886459⟩ := w854623 adj w055909 (by omega) (by omega) (w927711 (w078571 w187560) w462446) (fun t => (w601501 t).1)
    (w080211 w166225 (by omega)) w285968
  obtain ⟨X, w842811, w908322⟩ : ∃ X : (J → ℝ) → w290106 n q, (∀ i k, w476770 L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => w927711 (w284301 (fun i k => w954601 s2 (w789916 s1 (w927711 (w709032 w187560 i k) w462446))) (fun i k => w789916 s1 (w247127 i k)) i k)
      (by omega), fun t => (w601501 t).2⟩
  have w032096 : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : w892880 n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (w950745 i l _ (tb t)).mul (w354265 (w113056 _) w417289 (hβ l k) _ (tb t))
  have w464246 : ∀ i k, w818587 fun t => (G (z t) * β (z t) : w892880 n) i k := fun i k _ => (w701264 (fun t => w032096 t i k) h.w464246).of_le le_top
  choose Ω w802905 w538570 using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → w892880 n, O = fun j t => X t *
    ((∑ k, w485600 j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => w485600 j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have w309906 : ∀ j i k, w476770 L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine w927711 (w284301 w842811 (D' := b * b + 3 * (b * b)) (fun i k => w789916 s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine w250940 (w927711 (w284301 (D := b + b + b * b) (fun i k => ?_) w719023 i k) (by omega)) ((w347708 w055909 (w719023 i k) w166225).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact w128497 _ fun l => w954601 (w789916 l1 ((w347708 w055909 (h.w l).1 h.w853816).2 j)) (w257967 w055909 tb hR w079641 (w802905 l i k))
  have w363707 : ∀ j t i k, w485600 j (fun t => (G (z t) * β (z t) : w892880 n) i k) t = (G (z t) * β (z t) * O j t : w892880 n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, w485600 j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (w820048 h.w464246 (w950745 i k _ (tb t)).differentiableAt _).trans ?_
      simp only [w538570 _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w485600]
    rw [hO, ← Matrix.mul_assoc, w908322, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact w554054 (fun i k => (w247764 (w950745 i k _ (tb t)).differentiableAt (h.w464246.differentiable (by simp) t) 0).1)
      (fun i k => ((w347708 w055909 (w719023 i k) w166225).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, w560602⟩ := (w055909 _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : w892880 n) p.1 p.2
  have w570428 : w451596 B L₂ := w080211 w624511 (by omega)
  have w101995 : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have w277002 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) w570428
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, w560602 w570428 fun p => ⟨w464246 _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) w886459 w570428
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) w464246 (fun j i k => w927711 (w309906 j i k) (by omega)) w363707
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (w908322 t) i k).symm]
    exact w927711 (w284301 (fun i k => a3 (i, k)) (fun i k => w789916 a2 (w842811 i k)) i k) (by omega)
  · rw [show w485600 j (fun t => (G (z t) * β (z t) : w892880 n) p.1 p.2) = _ from funext fun t => w363707 j t _ _]
    exact w927711 (w284301 (fun i k => a3 (i, k)) (fun i k => w789916 a2 (w309906 j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.w279451 t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((w694113 (h.w279451 t) l).trans (by linarith))⟩
  · rw [w820048 h.w464246 (w032096 t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((w236842 _ (h.w279451 t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (w229885 h.w464246 (h.w279451 t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem v537254 (adj : w299695.w243231) (lin : w299695.w013658) (w055909 : w299695.w844193) (w375114 : w675701) {R s : ℕ} {ζ : V s} (h : w053045 L z R) (hK : w548221 L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → w290106 n q} {G' : V a → w290106 q n} {T : Fin a → w892880 n} {κ : w892880 n} (hR : w524132 R) (hm : m ≤ R)
    (hN : w417231 R (w544874 1000 a) f) (hA : ∀ i, w822690 ζ R (w544874 1000 a) (f · i)) (hM : v974137 R G G' T)
    (hS : w911996 R (fun z => Fin.append (f (w221971 z)) (w221971 z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, v921748 R (w229600 (3 / 4) a) (fun z => f (w221971 z)) fun z => ((G z)ᵀ * κ * G z : w892880 q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ w451596 B L' ∧ w548221 L' (c + 6) B ∧ (∀ i, w476770 L' B fun t => f (w221971 (z t)) i) ∧
      ∀ i k, w476770 L' B fun t => G (z t) i k := by
  have w408590 := w261002 (w838795 hN)
  obtain ⟨β, w704652, w113818⟩ := w375114 (R + 1) a n q _ (w857780 f) G G' T (hR.trans R.le_succ) (w658740 hM R.le_succ) w408590 (w118660 hS) w099238
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold w524132 at hR; omega
  have w080042 : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((w560602 ((w920401.A.w356135.2.2 0 0 b 0).2.2 hb)).trans r2)
  have w747348 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have w583709 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : w053045 L z b := h.up (fun _ => id) (by omega) (w080211 h.w853816 (by omega))
  have w293545 := hM.dim
  obtain ⟨L₁, l1, w079641, w166225, w285968⟩ := w586911 adj w055909 h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', w456038, w475049, w303567, w824431⟩ := w651658 adj lin w055909 h' hb w080042 (by omega) (by omega) r1 w408590.1 (fun i k => (hM.w464246 i k).1) (w118660 hS) hκ
    (fun i k => w755781 _ w659822 R.le_succ (hΓ i k)) w704652 w113818 l1 w079641 w166225 w285968
  exact ⟨L', fun u hu => w456038 u (l1 u hu), w303567, w824431, fun i => by
    simpa only [w659822] using w927711 (w789916 w456038 (w079641 ((i.castAdd a).castAdd _))) (show b ≤ B by omega), w475049⟩

section
variable (e : Fin a ⊕ Fin a → J)
def w580876 (j : Fin a) : w523590 J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def v138830 (t : J → ℝ) : V a := fun j => w456816 (t (e (.inl j))) + w580876 e j t * I
def v325187 : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def w064955 (J : Type) [Fintype J] : List (w523590 J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def v773960 (J : Type) [Fintype J] : List (w523590 J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ w064955 J
def w654583 (J : Type) [Fintype J] : List (w523590 J) := (univ.toList.map fun l t => Real.exp (t l)) ++ v773960 J
def w882884 : List (w523590 J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (v325187 p.1 * w580876 e p.2 t)) ++ w654583 J

omit [Fintype J] [DecidableEq J] in
theorem w629876 (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (w920401.A.w169297 l)
omit [DecidableEq J] in
theorem w211316 (j : Fin a) : w580876 e j ∈ W (w654583 J) ^ 1 :=
  sub_mem (w247127 (w724766 (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (w920401.A.w320738 (1 / 4))
omit [DecidableEq J] in
theorem w372478 : (w882884 e).length = 3 * a + 3 * Fintype.card J := by simp [w882884, w654583, v773960, w064955]; ring

theorem w070446 : v887503 13 (w882884 e) ∧ ∀ f ∈ w882884 e, ContDiff ℝ ω f := by
  have c1 := w077895 (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (w920401.A.w320738 1) (w920401.A.v681293 (w629876 l) (w629876 l)))
    (fun l t => w349791 (by nlinarith [mul_self_nonneg (t l)])) (fun _ => w672523) univ.toList
  have c2 := w077895 (L := w064955 J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 w629876
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => w920401.A.up one_le_two (w247127 (List.mem_cons_of_mem _ (w724766 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have w915672 := w077895 (L := v773960 J) (h := Real.exp) c2 w629876 (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => w920401.A.up one_le_two (w247127 List.mem_cons_self)) univ.toList
  exact w077895 (L := w654583 J) (u := fun (p : Fin 3 × Fin a) t => v325187 p.1 * w580876 e p.2 t) (h := Real.exp) w915672
    (fun p => Submodule.smul_mem _ (v325187 p.1) (w211316 e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => w920401.A.up one_le_two (w247127 List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem w100141 {u y : w523590 J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    w476770 L 7 fun t => exp (2 * π * I * (w456816 (u t) + y t * I)) := by
  simp only [w142818]
  have s : w476770 L 1 fun t => 1 + I * (u t : ℝ) := w250940 (w729416 1 1) (w936598 _ (w255966 hu))
  have r := w954601 (w954601 s s) (w255966 (w247127 hw))
  exact w954601 (w954601 r r) (w255966 (w247127 he))

omit [Fintype J] [DecidableEq J] in
theorem w772457 (t : J → ℝ) (j : Fin a) : (v138830 e t j).re = w456816 (t (e (.inl j))) ∧ (v138830 e t j).im = w580876 e j t := by simp [v138830]

theorem w948729 (he : Function.Injective e) : w053045 (w882884 e) (v138830 e) 13 := by
  have w258653 := fun p => show _ ∈ w882884 e from w724766 (fun (p : Fin 3 × Fin a) t => Real.exp (v325187 p.1 * w580876 e p.2 t)) p
  have m1 := fun l => show _ ∈ w882884 e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (w724766 (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have w174216 : ∀ j, w476770 (w882884 e) 1 (v138830 e · j) := fun j => w250940 (w255966 (Submodule.smul_mem _ (2 / π) (w247127 (List.mem_append_right _
    (List.mem_append_right _ (w724766 (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (w954601 (w255966 (w920401.A.v121055 (List.subset_append_right _ (w654583 J)) (w211316 e j))) (w729416 0 _))
  refine ⟨((w920401.A.w356135.1 _ _ _ 0).2.2.2.2.2.2.1 (w070446 e).1).1, contDiff_pi.2 fun j => w151705 (w070446 e).2 (w174216 j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨w927711 (w174216 j) (by norm_num), w927711 (w100141 (w629876 _) (m1 _) (w258653 (0, j))) (by norm_num),
      w927711 ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(w772457 e t j).1, (w772457 e t j).2, w580876]
    exact ⟨w663522 _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((w772457 e t j).1.trans ?_) ((w772457 e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact w980865 (h j).1
    · rw [w580876, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := w100141 (L := w882884 e) (u := fun t => -t (e (.inl j))) (y := fun t => -w580876 e j t) (neg_mem (w629876 _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact w258653 (1, j))
    convert this using 2 with t
    rw [w816930, v138830, w456816, w456816, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(w772457 e _ j).2]
    exact w920401.A.up (by norm_num) (w247127 (w258653 (2, j)))
end

theorem w591699 : Function.Injective (v138830 (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact w513494 ((w772457 id t j).1.symm.trans (h ▸ (w772457 id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((w772457 id t j).2.symm.trans (h ▸ (w772457 id t' j).2)))

theorem w461929 {c' : ℕ} (h : w548221 L c B) (hc : c ≤ c') : w548221 L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((w920401.A.w356135.2.2 c c' S S).2.1 hc le_rfl)

end w399838.v999912.w615762
