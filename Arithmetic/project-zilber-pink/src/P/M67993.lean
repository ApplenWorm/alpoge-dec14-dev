import P.M49080
import P.M47911

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.L
open Matrix Complex Finset
variable {n : ℕ} {L : w148367 n} {c c' : Fin n → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ}

variable (L) in
def v926915 (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := I • ad L ℂ c
variable (L) in
def v692636 (c : Fin n → ℂ) : Prop := v926915 L c * v926915 L c * v926915 L c = v926915 L c
variable (L) in
def w938593 (c v : Fin n → ℂ) : Prop := w804872 (v926915 L c) *ᵥ v = v

theorem w906345 {y : Fin n → ℝ} (h : y ∈ w715738 L) : v692636 L (v337716 y) := by
  rw [v692636, ← pow_three', v926915, smul_pow, w178239 h, I_pow_three, neg_smul_neg]
theorem w456998 (c : Fin n → ℂ) : v926915 L c * v926915 L c = -ad L ℂ c ^ 2 := by
  rw [v926915, smul_mul_smul_comm, I_mul_I, neg_one_smul, pow_two]
theorem w992889 (D : w063846) (y : w295602 D.n ℝ) : D.pm y = w415392 (v926915 D.L (v337716 y)) := by
  rw [w415392, w456998, ← sub_eq_add_neg]; rfl
theorem w957593 (D : w063846) (y : w295602 D.n ℝ) : D.v132842 y = w804872 (v926915 D.L (v337716 y)) := by
  rw [w804872, w456998, ← neg_add', smul_neg, add_comm]; rfl
theorem w584887 (D : w063846) (v : w427199 D.n ℂ) (y : w295602 D.n ℝ) : D.w746031 v y ↔ w646443 (v926915 D.L (v337716 y)) v := by
  rw [w063846.w746031, w992889, w957593]; rfl
theorem w661537 (c w : Fin n → ℂ) : ad L ℂ (v926915 L c *ᵥ w) = v926915 L c * ad L ℂ w - ad L ℂ w * v926915 L c := by
  rw [v926915, smul_mulVec, w758509, w343292, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem w938593.wt (h : v692636 L c) {v : Fin n → ℂ} (u : w938593 L c v) : v926915 L c *ᵥ v = -v := by
  conv_lhs => rw [← u, mulVec_mulVec, w139403 h, neg_mulVec, u]
theorem w938593.add {v w : Fin n → ℂ} (u : w938593 L c v) (u' : w938593 L c w) : w938593 L c (v + w) := by rw [w938593, mulVec_add, u, u']
theorem w938593.v121055 {v w : Fin n → ℂ} (u : w938593 L c v) (u' : w938593 L c w) : w938593 L c (v - w) := by rw [w938593, mulVec_sub, u, u']
theorem w938593.rel (h : v692636 L c) (u : w938593 L c (c - c')) : v926915 L c * v926915 L c' - v926915 L c' * v926915 L c = v926915 L c - v926915 L c' := by
  have e := w661537 (L := L) c (c - c')
  rw [u.wt h, w846479, w550753] at e
  simp only [v926915] at e ⊢
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) I • e
theorem w938593.w118672 (h : v692636 L c) (h' : v692636 L c') (u : w938593 L c (c - c')) (v : Fin n → ℂ) : w938593 L c v ↔ w938593 L c' v :=
  ⟨fun k => by rw [w938593, ← k, mulVec_mulVec, (w392085 h (u.rel h)).2],
    fun k => by rw [w938593, ← k, mulVec_mulVec, (w392085 h' (w169351 (u.rel h))).2]⟩
theorem w954675.v926915 (a : w954675 L g) (e : g * g' = 1) (c : Fin n → ℂ) : v926915 L (g *ᵥ c) = g * v926915 L c * g' := by
  rw [w581521.L.v926915, a.w819044 e, w581521.L.v926915, mul_smul_comm, smul_mul_assoc]
theorem w954675.w246440 (a : w954675 L g) (e : g * g' = 1) (h : v692636 L c) : v692636 L (g *ᵥ c) := by
  rw [v692636, a.v926915 e]; exact w938854 (mul_eq_one_comm.1 e) h
theorem w954675.up (a : w954675 L g) (e : g * g' = 1) {v : Fin n → ℂ} (u : w938593 L c v) : w938593 L (g *ᵥ c) (g *ᵥ v) := by
  rw [w938593, a.v926915 e, w667727 (mul_eq_one_comm.1 e), mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 e, mul_one, ← mulVec_mulVec, u]
theorem w226215 {Z : Fin n → ℂ} (h : ad L ℂ Z ^ 3 = 0) : w954675 L (w651116 (ad L ℂ Z)) := fun x => by
  have a := congrArg (fun M => ad L ℂ (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, zero_mulVec, w611040, w343292] at a
  rw [w528160 h a]
  simp only [w651116, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w512220, w758509, w343292]
theorem w710857 {y d : Fin n → ℝ} (h : v926915 L (v337716 y) *ᵥ v337716 d = -v337716 d) : d = 0 := funext fun i => by
  rw [v926915, smul_mulVec, w108612, ← w801708] at h
  simpa [v337716] using congrArg re (congrFun h i)
theorem w833659 {A v : Matrix (Fin n) (Fin n) ℝ} (k : w646443 (I • A.map ofReal) (v.map ofReal)) : v * A = A * v := by
  let σ : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ := (starRingEnd ℂ).mapMatrix
  have s1 : ∀ M, σ ((2 : ℂ)⁻¹ • M) = (2 : ℂ)⁻¹ • σ M := fun M => by ext; simp [σ, map_ofNat]
  have s2 : σ (I • A.map ofReal) = -(I • A.map ofReal) := by ext; simp [σ]
  have w624511 : σ (v.map ofReal) = v.map ofReal := by ext; simp [σ]
  have w456038 := congrArg σ k.1
  have w475049 := congrArg σ k.2
  simp only [w415392, w804872, map_mul, map_sub, map_add, map_one, map_zero, s1, s2, w624511] at w456038 w475049
  refine Matrix.map_injective ofReal_injective (smul_right_injective _ I_ne_zero ?_)
  have m : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map ofReal = X.map ofReal * Y.map ofReal := fun X Y =>
    Matrix.map_mul (f := ofRealHom)
  simp only [m]
  rw [← mul_smul_comm, ← smul_mul_assoc]
  obtain ⟨w303567, w824431⟩ := k
  generalize I • A.map ofReal = H at *
  linear_combination (norm := (simp only [w415392, w804872, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) w475049 - w303567 + w456038 - w824431

theorem w972975 (D : w063846) (a : D.w498032) (z z' : Fin a.m → ℂ) : D.e2 (a.w366591 (z + z')) = D.e2 (a.w366591 z) * D.e2 (a.w366591 z') := by
  have mp : ∀ y : Fin D.n → ℤ, ad D.L ℂ (fun i => y i) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ y) := fun y => by
    ext p q
    simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ z, ad D.L ℂ (a.w366591 z) = ∑ j, z j • (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun z => by
    simp only [w063846.w498032.w366591, w963047, w758509, mp]
  have t : ∀ z z' w855427, ad D.L ℂ (a.w366591 z) * ad D.L ℂ (a.w366591 z') * ad D.L ℂ (a.w366591 w855427) = 0 := fun z z' w855427 => by
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, (a.w067924 _ _ _).2, map_zero, smul_zero,
      sum_const_zero]
  have k : Commute (ad D.L ℂ (a.w366591 z)) (ad D.L ℂ (a.w366591 z')) := by
    rw [e, e]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map ?_ _).smul_left _).smul_right _
    exact sub_eq_zero.1 (by rw [← w343292, (a.w067924 i j i).1, w611040])
  show w651116 _ = w651116 _ * w651116 _
  rw [← w451417 k (t _ _ _) (t _ _ _)]
  simp only [e, Pi.add_apply, add_smul, sum_add_distrib]

theorem w337615 : N.w781405 := fun D => by
  have w246440 : ∀ {y}, y ∈ D.X → v692636 D.L (v337716 y) := fun h => w906345 (connectedComponentIn_subset _ _ h)
  have tr : ∀ g x y, N.w165337 D g x y ↔ y ∈ D.X ∧ w938593 D.L (v337716 y) (v337716 y - g *ᵥ v337716 x) := fun g x y => by
    rw [N.w165337, w957593]; rfl
  refine ⟨fun Z h => ⟨isUnit_det_of_right_inverse (w083234 h), w226215 h⟩, w972975 D, fun x hx => ?_⟩
  have w144888 : ad D.L ℝ x ^ 3 = -ad D.L ℝ x := (connectedComponentIn_subset _ _ hx).1
  refine ⟨⟨isUnit_det_of_right_inverse (w310680 w144888), w582246 w144888⟩, fun ξ h => ?_,
    fun v k => w833659 (by rwa [w584887, v926915, w108612] at k), fun g y a t => ?_⟩
  · have e := w661537 (L := D.L) (v337716 x) ξ
    rw [show v926915 D.L (v337716 x) *ᵥ ξ = ξ by conv_lhs => rw [← h, mulVec_mulVec, w992889, w055057 (w246440 hx), ← w992889, h]] at e
    have c : _ * _ * _ = _ := w246440 hx
    exact (v388482 (H := -v926915 D.L (v337716 x)) (by linear_combination (norm := noncomm_ring) -c)
      (by linear_combination (norm := noncomm_ring) e)).2.2
  simp only [tr] at t ⊢
  have e := mul_nonsing_inv g a.1
  have a2 : w954675 D.L g := a.2
  have c' := a2.w246440 e (w246440 hx)
  have u := (t.2.w118672 (w246440 t.1) c' _).1 t.2
  refine ⟨fun y' t' => ?_, fun g' y' a' => and_congr_right fun hy' => ?_, fun v => ?_⟩
  · have := (((t.2.w118672 (w246440 t.1) c' _).2 ((t'.2.w118672 (w246440 t'.1) c' _).1 t'.2)).v121055 t.2).wt (w246440 t.1)
    rw [sub_sub_sub_cancel_right, show v337716 y' - v337716 y = v337716 (y' - y) from funext fun i => (ofReal_sub _ _).symm] at this
    exact sub_eq_zero.1 (w710857 this)
  · have e' := mul_nonsing_inv g' a'.1
    have a3 : w954675 D.L g' := a'.2
    rw [← mulVec_mulVec]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := k.add ((k.w118672 (w246440 hy') (a3.w246440 e' (w246440 t.1)) _).2 (a3.up e' t.2))
      rwa [mulVec_sub, sub_add_sub_cancel] at this
    · have := k.v121055 ((k.w118672 (w246440 hy') (a3.w246440 e' c') _).2 (a3.up e' u))
      rwa [mulVec_sub, sub_sub_sub_cancel_right] at this
  · rw [w584887, w584887, ← w249593 (mul_eq_one_comm.1 e) e, ← a2.v926915 e]
    exact ⟨w646443.v159054 (w246440 t.1) c' (t.2.rel (w246440 t.1)), w646443.v159054 c' (w246440 t.1) (w169351 (t.2.rel (w246440 t.1)))⟩

end w581521.L
