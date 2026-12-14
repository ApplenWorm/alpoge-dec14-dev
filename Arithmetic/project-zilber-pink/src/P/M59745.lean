import P.M06423
import P.M81660
import P.M64142
import P.M83225

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → w427199 n ℂ}
def w458267 (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem w458267.const (z : ℂ) : w458267 ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem w458267.add : w458267 ν a φ → w458267 ν a ψ → w458267 ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem w458267.mul : w458267 ν a φ → w458267 ν b ψ → w458267 ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem w458267.v078602 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, w458267 ν a (f i)) (s : Finset ι) : w458267 ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => w458267.add) (w458267.const 0) fun i _ => h i
theorem w458267.v227210 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, w458267 ν a (f i)) (s : Finset ι) : w458267 ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w458267.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def w576432 (ν : X → ℝ) (a : ℕ) (A : X → w427199 n ℂ) : Prop := ∀ i j, w458267 ν a fun x => A x i j
theorem w576432.const (M : w427199 n ℂ) : w576432 ν a fun _ => M := fun _ _ => w458267.const _
theorem w576432.add (h : w576432 ν a A) (k : w576432 ν a B) : w576432 ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem w576432.mul (h : w576432 ν a A) (k : w576432 ν b B) : w576432 ν (a + b) fun x => A x * B x :=
  fun i j => w458267.v078602 (fun l => (h i l).mul (k l j)) _
theorem w576432.smul (h : w576432 ν a A) (b : ℕ) (z : ℂ) : w576432 ν (b + a) fun x => z • A x := fun i j => (w458267.const z).mul (h i j)
theorem w576432.det (h : w576432 ν a A) : w458267 ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact w458267.v078602 (fun σ => (w458267.const _).mul (by simpa using w458267.v227210 (fun i => h (σ i) i) Finset.univ)) _
variable {D : w063846} {v : X → w295602 D.n ℂ} (h : ∀ i, w458267 ν a fun x => v x i)
include h
theorem w576432.ad : w576432 ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [w581521.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact w458267.v078602 (fun i => (h i).mul (w458267.const (a := 0) _)) _
theorem w576432.e2 : w576432 ν (a + a) fun x => D.e2 (v x) := by
  have := ((w576432.const 1).add ((w576432.ad h).smul a 1)).add (zero_add (a + a) ▸ ((w576432.ad h).mul (w576432.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def w777587 : Prop := ∀ (D : w063846) (a : D.w498032), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ → v089970 γ y ∈ a.set →
  ‖v089970 γ y‖ ≤ C * (1 + ‖y‖)
theorem v032406 {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : w063846} {M k : ℕ} {f : w295602 D.n ℝ → ℂ} {y : w295602 D.n ℝ}
theorem w245612 (ch : N.w722121) (w109143 : N.w781405) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ v376252 D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : w576432 (fun y : w295602 D.n ℝ => ‖y‖) 1 D.w046811 := w576432.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [v337716] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : w576432 (fun y : w295602 D.n ℝ => ‖y‖) 2 D.v132842 := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((w576432.const (a := 0) (D.v132842 D.y₀)).mul a).mul (w576432.const (a := 0) (D.v132842 D.y₀))).add
    (w576432.const (1 - D.v132842 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (w681439 ch w109143 m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem w477889 (cn : w731612) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.w825404 (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : w576432 (fun q : w295602 D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := w576432.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : w576432 (fun q : w295602 D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := w576432.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((w576432.const (a := 0) (D.v132842 D.y₀)).mul a).mul b).mul (w576432.const (a := 0) (D.v132842 D.y₀))).add
    (w576432.const (1 - D.v132842 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem w831494 (ch : N.w722121) (cn : w731612) (w541791 : w383603) (p : 0 < M) (h : D.w387038 M k f) (a : D.w498032) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, w512593, O, -, o', -, H⟩ := w541791 D M a a.K p a.w115587.1 a.w115587.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.w115587.1.image_of_continuousOn (((ch D).1 _ w350410).1.mono a.w115587.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (v715206.v121055 p w512593) o'))
  obtain ⟨B, hB⟩ := a.w236842
  obtain ⟨C₂, p₂, g2⟩ := w477889 (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.w366591 fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have w747348 := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.w366591 fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [w063846.w498032.w366591, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨v715206.w451526 p z, x, hx, rfl⟩).trans (le_abs_self C)
  have w570428 := (g2 _ x (a.w115587.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.w366591 fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.w115587.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 w512593).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) w570428 k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem w609506 (ch : N.w722121) (w109143 : N.w781405) (cn : w731612) (w541791 : w383603) (w321856 : v715206.w546966) (w419095 : w777587) (p : 0 < M) (d : 3 ∣ M) (h : D.w387038 M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := w245612 (D := D) ch w109143
  obtain ⟨𝒞, f1, f2, -⟩ := w321856 D M p d
  choose C C0 hC using w831494 ch cn w541791 p h
  choose S hS using w419095 D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := v783488.w851393.w206181 i
  have b : ‖f (v089970 γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, v207317 y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have w120277 := (g1 y m).trans (mul_le_mul_of_nonneg_right (v032406 (c0 y m).1 (c0 y m).2.1 (c0 _ (w893910 g m)).2.1 (w733844 cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← v930430] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ w120277 (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : w122178 D) (hc : Lie.w725101) (ce : Lie.w264051)
theorem w193957 (h : D.w750543 f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : v592540 D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((w733708 c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← v783488.w309628.w929001 c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def v407895 : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def w384715 (f : w295602 D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def w733344 (G : (Fin c.N → ℂ) → ℂ) (x : w295602 D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem w961761 (hy : y ∈ D.X) : IsOpen (v407895 y c) ∧ Convex ℝ (v407895 y c) ∧ Bornology.IsBounded (v407895 y c) ∧ 0 ∈ v407895 y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem w644568 {x : w295602 D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ v407895 y c ∧ w384715 y c f (c.cd x - c.cd y) = f x := by
  rw [v407895, w384715, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem w255142 {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ v407895 y c) : w384715 y c (w733344 y c G) z = G z := by
  rw [w384715, w733344, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem w175668 (f : w295602 D.n ℝ → ℂ) : fderiv ℂ (w384715 y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem w719460 (h : D.w750543 f) : DifferentiableOn ℂ (w384715 y c f) (v407895 y c) := ((w733708 c).1 h).comp (by fun_prop) fun _ h => h
theorem w090223 {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (v407895 y c)) : D.w750543 (w733344 y c G) := (w733708 c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [w733344, (c.bij.1 v m).2]; rfl)
theorem w846900 (w097175 : v783488.v824674) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (v407895 y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := w097175 D c
  exact (((m _).1 (w090223 c h) _ (w961761 c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((w961761 c hy).1.eventually_mem (w961761 c hy).2.2.2).mono fun _ => w255142 c)
include hc ce
theorem w886602 (hy : y ∈ D.X) (h : D.w750543 f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : w265480 (v407895 y c) a (w384715 y c f) := by
  obtain ⟨C₁, C0, h1⟩ := v783488.w309628.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, w669257, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (w961761 c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (v407895 y c)ᶜ).continuousOn
  refine ⟨w719460 c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (v407895 y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (v407895 y c)ᶜ)
  generalize infDist z (v407895 y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (v783488.w309628.v407895 c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (v783488.w309628.v407895 c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(v783488.w309628.v407895 c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem w590036 (hy : y ∈ D.X) (w293067 : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : w265480 (v407895 y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖w733344 y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (v407895 y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (w961761 c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (w644568 c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (v207317 x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := w293067
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (w644568 c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end w581521.w926680.J
