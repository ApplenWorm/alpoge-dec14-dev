import P.M05758
import P.M62028
import P.M57893
import P.M47911
import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : w063846} {y y' b v : w295602 D.n ℝ} {w ξ : w295602 D.n ℂ}

def w228811 (n : ℕ) : w295602 n ℝ →ₗ[ℝ] w295602 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem w836294 (x : w295602 n ℝ) : v337716 x = w228811 n x := rfl
theorem w427907 (x z : w295602 D.n ℝ) : D.w046811 x *ᵥ v337716 z = v337716 (ad D.L ℝ x *ᵥ z) := by rw [w063846.w046811, w108612, w801708]
theorem w915505 (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w770728 (h : y ∈ D.X) : v202846 D.L y = D.X := (connectedComponentIn_eq h).symm
theorem w925571 (h : y ∈ w715738 D.L) : b ∈ D.pp y ↔ w728383 D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ w383314 h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, w936305.1 p, neg_neg]⟩⟩
theorem w287471 : b ∈ Lie.pp D.L y ↔ w728383 D.L y b := by
  rw [w936305, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem w159910 (h : y ∈ w715738 D.L) : Lie.v142819 D.L y = w283160 D.L y := Set.ext fun b => (and_congr_left' w287471).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := w240553 (w396750 h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.w648953 a m
        have := w597312 (a := 1 - a * a) (w396750 h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        w597312 (w396750 h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.w648953 a m
        have := mul_pos (l a v k d) (l _ _ (p.w648953 h k) fun q => d (by rw [← v594492 h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem w766560 {s : ℂ} (e : D.w046811 y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.v132842 y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [w063846.pm, w063846.v132842, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem w623947 (e : D.w046811 y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.v132842 y *ᵥ w = w :=
  ⟨by rw [(w766560 e).1, sub_self, mul_zero, zero_smul], by rw [(w766560 e).2, I_mul_I]; module⟩
theorem w347431 (e : D.w046811 y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(w766560 e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem w088258 (p : w728383 D.L y v) : D.w046811 y *ᵥ (v337716 (ad D.L ℝ y *ᵥ v) + I • v337716 v) = I • (v337716 (ad D.L ℝ y *ᵥ v) + I • v337716 v) := by
  rw [mulVec_add, mulVec_smul, w427907, w427907, w936305.1 p, smul_add, smul_smul, I_mul_I, w836294 (-v), map_neg, w836294 v]; module
theorem w916007 (p : w728383 D.L y b) : D.w046811 y *ᵥ Lie.w596062 D.L y b = -I • Lie.w596062 D.L y b := by
  rw [Lie.w596062, Lie.w059037, mulVec_add, mulVec_smul, w427907, w427907, w936305.1 p, smul_add, smul_smul, neg_mul, I_mul_I, w836294 (-b), map_neg,
    w836294 b]
  module
theorem w697890 (e : D.w046811 y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ v337716 y = v337716 y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ v337716 y = I • ξ := by rw [w605519, show ad D.L ℂ (v337716 y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [w063846.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, w567354, one_mulVec]; simp
theorem w662347 {Y : w295602 D.n ℝ} (h : y ∈ w715738 D.L) (p : w728383 D.L y Y) (q : w728383 D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    w728383 D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [w936305, ← k, ← (p.ex h).1.w059037, ← (p.ex h).1.w059037, w936305.1 q, mulVec_neg]
theorem w004776 (h : y ∈ w715738 D.L) (m : b ∈ w283160 D.L y) : D.w046811 (w353116 D.L y b) *ᵥ (v337716 (w353116 D.L y b) - (v337716 y + I • Lie.w596062 D.L y b)) =
    I • (v337716 (w353116 D.L y b) - (v337716 y + I • Lie.w596062 D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := w858976 h m
  have q := w088258 (w662347 h p m.1 k)
  have r := congrArg (w228811 _) ((w392670 m).1 (rfl : w353116 D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(v337716 (ad D.L ℝ (w353116 D.L y b) *ᵥ b) + I • v337716 b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, w605519 b, map_sub, map_add, map_neg] at r
  simp only [Lie.w596062, Lie.w059037, w836294]
  linear_combination (norm := module) r - I_mul_I • w228811 _ (ad D.L ℝ y *ᵥ b)
theorem w444814 {M : w427199 n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem w331814 {Q G G' P : w427199 n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : w295602 n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem w628068 (h : y ∈ w715738 D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.w046811 y * D.w046811 y ^ 2 = -D.w046811 y := (pow_succ' _ 2).symm.trans (w178239 h)
  have a' : D.w046811 y ^ 2 * D.w046811 y = -D.w046811 y := (pow_succ _ 2).symm.trans (w178239 h)
  have a2 : D.w046811 y ^ 2 * D.w046811 y ^ 2 = -D.w046811 y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.w046811 y
  simp only [w063846.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.w046811 y ^ 2
theorem w541253 (h : y ∈ w715738 D.L) (m : b ∈ w283160 D.L y) :
    (D.pm (w353116 D.L y b) * D.pm y + (1 - D.pm (w353116 D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := w858976 h m
  have e := congrArg ofRealHom.mapMatrix (w426225 (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := w444814 (p.ex h).2.2.1
  have a : D.w046811 (w353116 D.L y b) = _ := (w108612 _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.w819044 (w426225 _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * w814766 D.L y = -(w814766 D.L y * ad D.L ℝ y) by
    rw [w814766]
    linear_combination (norm := noncomm_ring) w825663 D.L ℝ * w950197 h.1 - w825663 D.L ℝ * w606677 h.1 - w003932 (L := D.L) y * w178655 D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.w046811 y := (w108612 y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.w046811 y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (w814766 D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := w628068 h
  have c : D.pm (w353116 D.L y b) = G * D.pm y * G' := by
    simp only [w063846.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.w046811 y * e' * D.w046811 y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.w046811 y)ᴴ ^ 2 * Q = Q * D.w046811 y ^ 2 := by linear_combination (norm := noncomm_ring) (D.w046811 y)ᴴ * s - s * D.w046811 y
    simp [w063846.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have w617143 := w331814 q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have w020316 := w331814 q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, w617143, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, w617143, one_mulVec, sub_zero] at w020316
  exact d w020316
theorem w258724 (h : y ∈ w715738 D.L) (m : b ∈ w283160 D.L y) : D.co y (w353116 D.L y b) = Lie.w596062 D.L y b := by
  have a := (w623947 (w004776 h m)).1
  have c := (w766560 (D := D) (y := w353116 D.L y b) ((w567354 _).trans (zero_smul ℂ _).symm)).1
  have x := w347431 (w916007 m.1)
  rw [w063846.co, ← mulVec_smul, show I • _ = (D.pm (w353116 D.L y b) * D.pm y + (1 - D.pm (w353116 D.L y b)) * (1 - D.pm y)) *ᵥ Lie.w596062 D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (w541253 h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (w353116 D.L y b) *ᵥ Lie.w596062 D.L y b
theorem w799412 (h : y ∈ w715738 D.L) (m : b ∈ w283160 D.L y) : {x | w728383 D.L y x → x ∈ w283160 D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : w295602 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (w814766 D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (w814766 D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (w814766 D.L y)ᵀ = w814766 D.L y from (w396750 h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem w497102 (y b : w295602 D.n ℝ) : (fun i => (Lie.w596062 D.L y b i).re) = b := funext fun i => by simp [Lie.w596062, v337716]
theorem w648849 (h : y ∈ D.X) (m : b ∈ w283160 D.L y) : D.w062698 (Lie.w596062 D.L y b) y (w353116 D.L y b) :=
  ⟨(w770728 h).le ((w062206 (w915505 h)).1.ge ⟨b, m, rfl⟩), by rw [w697890 (w916007 m.1)]; exact (w623947 (w004776 (w915505 h) m)).2⟩
theorem w926741 : Lie.w264051 := fun _ _ h => ⟨w770728 h, Submodule.ext fun _ => w287471.trans (w925571 (w915505 h)).symm, fun _ m =>
  ⟨w258724 (w915505 h) ((w159910 (w915505 h)).le m), w648849 h ((w159910 (w915505 h)).le m)⟩⟩

end w581521.L
