import P.M82089
import P.M55511

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial
open L (w954675)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : w148367 n} {a b c : Type}
theorem v481252 [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem v817012 [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem v620471 (x : w295602 n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem w323583 : (w825663 L R).map f = w825663 L S := by ext i j; simp [w825663]
theorem w547636 (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem v674970 : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem v881710 : (1 : w427199 n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem w920045 (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem v689061 (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem w921474 (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem v098781 : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem w143256 (i : Fin n) : f ∘ (Pi.single i 1 : w295602 n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem v957874 (P : w295602 n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : w295602 n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem w883293 {g : w427199 n R} (h : w954675 L g) : w954675 L (g.map f) := v957874 _ (by simp [w581521.L.w611040]) (fun x y p q => by
    rw [mulVec_add, w581521.L.w512220, w581521.L.w512220, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, w581521.L.w758509, w581521.L.w758509, Matrix.mul_smul, Matrix.smul_mul, ← w143256 f, ← v481252, ← v620471, ← v620471, ← v817012, ← v817012, h]
theorem w731930 {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : w427199 n R} {N : w427199 m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem v089970 {A : w427199 n R} {μ : R} {y : w295602 n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem w231635 [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : w148367 n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem w296646 {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem w506545 {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem w163699 {S : Set (w427199 n K)} : g ∈ v888293 S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem w524466 {z : w427199 n K} : g ∈ v888293 {z} ↔ z * g.1 = g.1 * z := by simp [w163699]
theorem w282474 {x : w295602 n K} : g ∈ v817048 x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem w306240 : g ∈ G L K ↔ w954675 L g.1 ∧ ∀ z ∈ w481399 L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.v308409 g.mul_inv⟩⟩) w163699)
theorem w543918 {z : w427199 n K} (h : z ∈ w481399 L K) : z.map f ∈ w481399 L K' := v957874 _ (by simp [w581521.L.w611040]) (fun x y p q => by
    rw [w581521.L.w512220, mul_add, add_mul, p, q]) fun i t => by
  rw [w581521.L.w758509, Matrix.mul_smul, Matrix.smul_mul, ← w143256 f, ← v620471, ← v817012, ← v817012, h]
theorem w213023 (f : K →+* K') {A : w427199 n K} (h : ∀ z ∈ w481399 L K, z * A = A * z) : ∀ z ∈ w481399 L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : w427199 n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, v620471, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem w498036 (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  w306240.2 ⟨w883293 f (w306240.1 h).1, w213023 f (w306240.1 h).2⟩
theorem w061318 {z : w427199 n K} (hz : z ∈ w481399 L K) (a : w295602 n K) : ad L K (z *ᵥ a) = z * ad L K a := w231635 fun y => by
  rw [w581521.L.w605519, mulVec_mulVec, ← hz y, ← mulVec_mulVec, w581521.L.w605519 y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem w622365 {z : w427199 n K} (hz : z ∈ w481399 L K) : zᵀ * w825663 L K = w825663 L K * z := w581521.L.w307637 fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, w581521.L.w891079, w581521.L.w891079, w061318 hz, w061318 hz, hz x, mul_assoc]
theorem w839319 {h y : w295602 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem w535509 {h y : w295602 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem v347767 {h : w295602 n K} {I : ℤ → Prop} (P : w295602 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : w295602 n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem w800385 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) (P : w295602 n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : w295602 n K) : P y := v347767 P z ad w (hz.ge Submodule.mem_top)
theorem v989340 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  w231635 (w800385 hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem w767015 {c c' : ℕ} {h : w295602 n K} (hz : w873665 L c h) (hc : c ≤ c') : w873665 L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem w097886 {h y : w295602 n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [w839319, w839319, ← v620471, ← v481252, ← map_intCast f, ← w921474]; exact ⟨w296646 f, congrArg _⟩
theorem w396320 {h y : w295602 n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  v347767 (f ∘ · ∈ lo L (f ∘ h) i) (by simp [v098781]) (fun x y p q => by simpa only [v689061] using add_mem p q)
    (fun _ p _ q => w535509 p ((w097886 f).2 q)) m
theorem w311310 {m : ℕ} {L' : w148367 m} {A : Matrix (Fin m) (Fin n) K} {h y : w295602 n K} {h' : w295602 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [w839319] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem w454697 {m : ℕ} {L' : w148367 m} {A : Matrix (Fin m) (Fin n) K} {h y : w295602 n K} {h' : w295602 m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  v347767 (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => w535509 p (w311310 e q)) p
theorem w497292 {h x y : w295602 n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [w839319] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (w581521.L.w343292 h x).symm, p, w581521.L.w758509, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem w265827 {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := v660036 (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (w579807 v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def w044465 (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem w572887 (s : Finset ℤ) (μ : K) : aeval μ (w044465 s) = ∏ i ∈ s, (μ - i) := by simp [w044465, map_prod]
theorem w343621 (h : w295602 n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (w044465 s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [w044465] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := w044465 s)
    have n0 : (w044465 s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, w572887]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show w044465 (insert a s) = (X - C (a : ℚ)) * w044465 s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (w044465 s).eval (a : ℚ) • y = aeval (ad L K h) (w044465 s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (w839319.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show w044465 s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * w044465 s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem w875699 {c : ℕ} {h : w295602 n K} : w873665 L c h ↔ aeval (ad L K h) (w044465 (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => v989340 z fun i m y p => by
    rw [w767011 (w839319.1 p), w572887, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using w343621 h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem w149089 (A : w427199 n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : w427199 n K →+* w427199 n K').toRatAlgHom A p).symm
theorem w899071 {c : ℕ} {h : w295602 n K} : w873665 L c (f ∘ h) ↔ w873665 L c h := by
  rw [w875699, w875699, ← v620471, ← w149089, ← v674970 f]; exact ⟨w506545 f, congrArg (Matrix.map · f)⟩
theorem w267980 (c : ℕ) : w873665 L c (0 : w295602 n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : w295602 n K)) (i := 0) (by simp) (w839319.2 (by simp [w581521.L.w611040]))
theorem w034678 {c : ℕ} {h : w295602 n K} (z : w873665 L c h) {M : w427199 n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [v089970 (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [w377612 L z hi m]
theorem tor {c : ℕ} {x : w295602 n K} (z : w873665 L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := w034678 z (fun _ _ => w839319.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := w034678 z (fun _ _ => w839319.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := v989340 z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, w306240.2 ⟨show w954675 L (aeval (ad L K x) p) from w800385 z _ (by simp [w581521.L.w611040]) (fun x y p q => by
    rw [mulVec_add, w581521.L.w512220, w581521.L.w512220, mul_add, add_mul, p, q]) fun i _ a m => v989340 z fun j _ y m' => ?_,
    fun M m => w731930 (m x) p⟩, hp, fun M m => w731930 m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (w497292 m m'), hp i a m, hp j y m', w581521.L.w758509, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem w037137 {T : Submodule K (w295602 n K)} (R : w288919 L T) {c c' : ℕ} {b : ℝ} (ok : v364617 L v c b) (hπ : ∀ i, w779333 v b (R.π i)) {a : w295602 n K}
    (m : a ∈ T) (z : w873665 L c' a) : v080436 v (b * b) a := by
  have w277002 := one_pos.le.trans (w659968 v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := w231635 fun y => by
    have := (R.w648953 a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.w648953 a m).2 i).1, smul_comm]
  have p : w779333 v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine v660036 _ w277002 fun i _ => ?_
    have := w767011 ((R.w648953 a m).2 i).1 (w044465 (Finset.Icc (-c') c'))
    rw [w875699.1 z, zero_mulVec, w572887, eq_comm, smul_eq_zero_iff_left (R.w314679 i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (w579807 v t)).trans (hπ i j k)
  have q : v080436 v (1 * b) (w825663 L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (w825663 L K *ᵥ a), w581521.L.w891079]
    exact v660036 _ (by positivity) fun i _ => (w666541 v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le w277002 i i
  have r : w779333 v 1 (w825663 L K).adjugate := fun i j => by
    rw [← w323583 (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact w579807 v _
  intro i
  have s := r.v821038 q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (w461923 v _)) w277002)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s w277002)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem w770535 {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem w045500 (v : v921748 l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, w770535 h]
theorem w566889 (v : v921748 l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : w789840 q A) (σ : ℂ ≃+* ℂ) :
    w779333 v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := w265827 (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← w045500 v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end w581521.w608183.w421579
