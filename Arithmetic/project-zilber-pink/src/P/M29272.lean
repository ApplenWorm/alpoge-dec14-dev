import P.M66869
import P.M20186
import P.M83225
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.Y
open Matrix Complex Filter Topology Metric
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w508730 w863079 w356276 w165106 v449048)
open w581521.w964983.P (w350410 w400558 w611667)
variable {D : w063846} {x y : w295602 D.n ℝ} {g : w427199 D.n ℂ}

theorem w598952 : D.co x x = 0 := by
  rw [w063846.co, show D.pm x *ᵥ v337716 x = 0 from N.w019269.w122675 (N.w019269.w567354 _), mulVec_zero, smul_zero]
theorem w043041 : D.e2 0 = 1 := by rw [w063846.e2, L.w611040]; simp
theorem w917342 (g : w427199 D.n ℂ) (x : w295602 D.n ℝ) : D.w825404 g x = D.w825404 (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [w063846.w825404, w063846.w825404, w598952, w043041, mul_one, mul_assoc _ g]
theorem w697322 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → w427199 D.n ℂ} (h : w508730 𝓡 A) (x : w295602 D.n ℝ) :
    (fun p => D.w825404 (A p) x) ∈ 𝓡 := by
  have k := ((((w508730.const (D.v132842 D.y₀)).mul h).mul (w508730.const (D.e2 (D.co D.y₀ x)))).mul (w508730.const (D.v132842 D.y₀))).add
    (w508730.const (1 - D.v132842 D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [w063846.w825404, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def w007744 (x : w295602 D.n ℝ) (g : w427199 D.n ℂ) : w295602 D.n ℝ := Classical.epsilon (w165337 D g x)
theorem v554185 (h : ∃ y, w165337 D g x y) : w165337 D g x (w007744 x g) := Classical.epsilon_spec h
theorem w686330 (g : w427199 D.n ℝ) (w : w295602 D.n ℝ) : g.map ofReal *ᵥ v337716 w = v337716 (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem w341187 {g : w427199 D.n ℝ} (t : w165337 D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [w686330, show v337716 y - v337716 (g *ᵥ x) = v337716 (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.w046811 y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, w400558 t.1, smul_mulVec, e, N.w019269.w307075, w686330] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [v337716] using congrArg im (congrFun this i))
theorem w902578 (R : Type) [CommRing R] (v : w295602 D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem v185148 (a : D.w498032) (g : w427199 D.n ℂ) (c : Fin a.m → ℂ) (x : w295602 D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.w825404 (g * D.e2 (a.w366591 (ζ • c))) x := by
  have k : w863079 (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (w697322 ((w508730.const g).mul (w863079.e2 (D := D) (k.v714144 fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem w766587 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : w295602 D.n ℝ → ℂ}
    (h : D.w750543 f) {c : E → w295602 D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (w088230 h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (w109143 : w781405)
include w109143
theorem w911380 (hx : x ∈ D.X) (a : v298013 D g) (t : w165337 D g x y) : w007744 x g = y :=
  (((w109143 D).2.2 x hx).2.2.2 g y a t).1 _ (v554185 ⟨y, t⟩)
theorem w354353 (hx : x ∈ D.X) (a : v298013 D g) (t : w165337 D g x y) {g' y'} (a' : v298013 D g') :
    w165337 D g' y y' ↔ w165337 D (g' * g) x y' := (((w109143 D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem w754151 (w557745 : N.w943397) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → w427199 D.n ℂ} {p : E} (hx : x ∈ D.X)
    (w464246 : w508730 (w356276 p) G) (ga : ∀ q, v298013 D (G q)) (t : w165337 D (G p) x y) : (∀ᶠ q in 𝓝 p, w165337 D (G q) x (w007744 x (G q))) ∧
      Tendsto (fun q => w007744 x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (w007744 x (G q))) p := by
  obtain ⟨Φ, w079063, -, h⟩ := w557745 D _ w350410 y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := w508730.w464246 (A := fun q => (G q * (G p)⁻¹ : w427199 D.n ℂ)) (w464246.mul (w508730.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, w007744 x (G q) ∈ O ∧ w165337 D (G q) x (w007744 x (G q)) ∧
      Φ (G q * (G p)⁻¹ : w427199 D.n ℂ) = D.co D.y₀ (w007744 x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := w165106 (ga q) (v449048 (ga p) u)
    obtain ⟨y', w747348, w583709, w462446⟩ := hq a2
    rw [w354353 w109143 hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at w583709
    rw [w911380 w109143 hx (ga q) w583709]; exact ⟨w747348, w583709, w462446.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (w079063.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.w498032)
theorem w038680 (z : Fin a.m → ℂ) : v298013 D (D.e2 (a.w366591 z)) := (w109143 D).1 _ (by
  simp only [w063846.w498032.w366591, L.w963047, L.w758509, w902578, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.w067924 _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem w116488 {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.w366591 z) * D.e2 (a.w366591 z') = 1 := by
  rw [← (w109143 D).2.1, h, show a.w366591 0 = 0 by simp [w063846.w498032.w366591], w043041]
theorem w868153 (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.w499190 M, w323984 D.L D.y₀ γ ∧ v930430 D γ = D.e2 (a.w366591 fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → w427199 D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.w366591 fun j => 2 * M * n j) := fun n => by
    rw [show (a.w366591 fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [w063846.w498032.w366591, Finset.mul_sum, mul_assoc], w063846.e2, L.w758509, w902578, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : w427199 D.n ℤ →+* w427199 D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact w116488 w109143 a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : w165337 D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact w341187 t' ▸ t.1
  have ia : w323984 D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← w902578, ← w902578, e, (w038680 w109143 a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.w619373 (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : w731612)
include cn
theorem w241474 {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.w062698 (a.w366591 z) x y) :
    v376252 D y * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ 2 = ‖D.w825404 (w595371 D x * D.e2 (a.w366591 (-star z + z))) x‖ := by
  have e : (D.e2 (a.w366591 z)).map star = D.e2 (a.w366591 (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.w366591 z)) = ad D.L ℂ (a.w366591 (star z)) := by
      ext i j; simp [ad, w063846.w498032.w366591, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [w063846.e2, w063846.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (w038680 w109143 a z) x hx y t).2.2, e, inv_eq_right_inv (w116488 w109143 a (add_neg_cancel _)), (w109143 D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.w062698 (a.w366591 z) x y) :
    v376252 D x ≤ v376252 D y * ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := v185148 a (w595371 D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, w915672, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨w747348, w583709, -⟩ := c1 _ (w038680 w109143 a _) x hx y t
    rw [hp, w583709]
    refine mul_ne_zero (fun c => ?_) w747348
    by_cases e : x = y
    · subst e; exact (w915672 x hx).1.ne' (by rw [v376252, c, norm_zero])
    · exact (mul_pos (w915672 x hx).1 (w915672 y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.w366591 0 = 0 by simp [w063846.w498032.w366591], w043041, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← w241474 w109143 a cn hx t] at this
omit w109143 in
theorem w354482 : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, w915672, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (w915672 _ w350410).2.2.2.2
  have k : w863079 (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, w858269, hB⟩ := w697322 ((w863079.e2 (D := D) (k.v714144 fun j i => (a.N j i : ℂ))).mul
    (w863079.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (w915672 _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, w858269, fun z x hx => by rw [w917342]; exact hB (z, ⟨x, hx⟩)⟩
theorem w609506 {f : w295602 D.n ℝ → ℂ} (hf : f ∈ D.w414667) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.w062698 (a.w366591 z) x y → ‖f y / D.w825404 (D.e2 (a.w366591 z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, w915672, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (w915672 _ w350410).2.2.2.2
  obtain ⟨B, b, w858269, hB⟩ := w354482 a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have w744651 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low w109143 a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, w838305, -, w862646, -⟩ := w915672 x hx
  obtain ⟨w223984, y2, w501625, -⟩ := w915672 y t.1
  have h3 : 1 ≤ T * v376252 D x := w862646.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have w271445 := norm_nonneg (D.w825404 (D.e2 (a.w366591 z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.w825404 (D.e2 (a.w366591 z)) x‖ = j at h1 h2 w271445
  have h4 : 1 ≤ T * (v376252 D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 w744651)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right w744651 w838305)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) w744651
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg w744651 (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have w911673 : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left w501625 (mul_nonneg w744651 (sq_nonneg j))
    have w624511 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w271445 h2 2) (mul_nonneg w744651 C0)
    rw [mul_pow, ← pow_mul] at w624511
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) w911673 e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end w581521.w964983.Y
