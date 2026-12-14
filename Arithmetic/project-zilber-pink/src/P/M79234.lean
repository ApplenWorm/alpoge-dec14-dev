import P.M62294
import P.M70457

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A Filter Topology
open NormedSpace (exp)
open W (w997872)
open w964983 (w379299 v376252 w595371 w731612)
open w964983.P (v879687 E w350410)
open N (v298013 w165337)

section
variable {R : Type} [Field R] {a b : ℕ} {φ : Matrix (Fin a) (Fin b) R} {A : w427199 a R} {B : w427199 b R}
def w109292 (φ : Matrix (Fin a) (Fin b) R) : Subalgebra R (w427199 a R × w427199 b R) where
  carrier := {p | p.1 * φ = φ * p.2}
  mul_mem' {p q} h k := show p.1 * q.1 * φ = φ * (p.2 * q.2) by
    rw [Matrix.mul_assoc, show q.1 * φ = _ from k, ← Matrix.mul_assoc, show p.1 * φ = _ from h, Matrix.mul_assoc]
  add_mem' {p q} h k := show (p.1 + q.1) * φ = φ * (p.2 + q.2) by
    rw [Matrix.add_mul, Matrix.mul_add, show q.1 * φ = _ from k, show p.1 * φ = _ from h]
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
theorem w842948 (h : A * φ = φ * B) (p : IsUnit A.det) (q : IsUnit B.det) : A⁻¹ * φ = φ * B⁻¹ := by
  rw [← nonsing_inv_mul_cancel_left A (φ * B⁻¹) p, ← Matrix.mul_assoc A, h, mul_nonsing_inv_cancel_right _ _ q]
theorem w883966 : (1 : w427199 a R) * φ = φ * (1 : w427199 b R) := (w109292 φ).one_mem
theorem w102928 (c : R) (h : A * φ = φ * B) : (c • A) * φ = φ * (c • B) := by rw [Matrix.smul_mul, h, Matrix.mul_smul]
theorem w206999 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A * A') * φ = φ * (B * B') :=
  (w109292 φ).mul_mem (x := (A, B)) (y := (A', B')) h k
theorem w190283 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A + A') * φ = φ * (B + B') := by
  rw [Matrix.add_mul, h, k, Matrix.mul_add]
theorem w665977 {A' B'} (h : A * φ = φ * B) (k : A' * φ = φ * B') : (A - A') * φ = φ * (B - B') := by
  rw [Matrix.sub_mul, h, k, Matrix.mul_sub]
theorem w393643 (h : A * φ = φ * B) : A ^ 2 * φ = φ * B ^ 2 := by rw [sq, sq]; exact w206999 h h
theorem w555077 (h : A * φ = φ * B) (v : w295602 b R) : A *ᵥ φ *ᵥ v = φ *ᵥ B *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem w323419 [CharZero R] {D : w063846} (l : w295602 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : w295602 D.n R) : l x = 0 := by
  obtain ⟨w, hw⟩ := (vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (w084195 (R := R) D.mem).isUnit))
    fun i => l (Pi.single i 1)
  have e : ∀ v, l v = w ⬝ᵥ w825663 D.L R *ᵥ v := fun v => by
    rw [dotProduct_mulVec, show w ᵥ* _ = _ from hw, pi_eq_sum_univ' v, map_sum, ← pi_eq_sum_univ' v]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [e, w128633 D.mem (x := w) (mulVec_injective (funext fun u => ?_)), zero_dotProduct]
  rw [w605519, zero_mulVec, neg_eq_zero]
  refine eq_zero_of_vecMul_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ fun v => ?_)
  rw [← dotProduct_mulVec, w519622, ← e, h, neg_zero]
end
open scoped Matrix.Norms.Operator in
theorem v136111 {a b : ℕ} {A : w427199 a ℝ} {B : w427199 b ℝ} (S : Subalgebra ℝ (w427199 a ℝ × w427199 b ℝ)) (h : (A, B) ∈ S) : (exp A, exp B) ∈ S :=
  S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).prodMk
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)).tendsto_sum_nat (.of_forall fun _ => sum_mem fun k _ =>
      S.smul_mem (pow_mem h k) _)
theorem w883369 {n : ℕ} (Z : w295602 n ℂ) : ∃ u v, Z = v337716 u + I • v337716 v :=
  ⟨fun j => (Z j).re, fun j => (Z j).im, funext fun j => (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _))⟩
def w385141 {n : ℕ} (G : ℝ → w427199 n ℂ) (A : w427199 n ℂ) : Prop := G 0 = 1 ∧ (∀ s t, G (s + t) = G s * G t) ∧
  ∀ l : w427199 n ℂ →ₗ[ℝ] ℂ, HasDerivAt (fun t => l (G t)) (l A) 0
theorem w384966 {n : ℕ} {M : ℝ → w427199 n ℂ} {A : w427199 n ℂ} (z : M 0 = 1) (h : ∀ i j, HasDerivAt (M · i j) (A i j) 0) :
    HasDerivAt (fun t => (M t).det) A.trace 0 := by
  simp only [det_apply']
  convert HasDerivAt.fun_sum fun (σ : Equiv.Perm (Fin n)) _ => (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => h (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  rw [Finset.sum_eq_single 1 (fun σ _ s => ?_) (by simp)]
  · simp [z, trace]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _)
  obtain ⟨j, m, k⟩ := Finset.exists_mem_ne (Equiv.Perm.one_lt_card_support_of_ne_one s) i
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨k, Finset.mem_univ j⟩) (by rw [z, one_apply_ne (Equiv.Perm.mem_support.1 m)])
theorem w720096 {n : ℕ} {G : ℝ → w427199 n ℂ} {A P M : w427199 n ℂ} (d : w385141 G A) (e : P * M * P = P) :
    HasDerivAt (fun t => (v879687 P (G t * M)).det) (P * (A * M) * P).trace 0 :=
  w384966 (by rw [d.1, one_mul, w964983.P.w961827 e]) fun i j => (d.2.2 ((entryLinearMap ℝ ℂ i j).comp
    ((LinearMap.mulRight ℝ P).comp ((LinearMap.mulLeft ℝ P).comp (LinearMap.mulRight ℝ M))))).add_const _
theorem w220534 {ψ : ℝ → ℂ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ χ : ℝ → ℂ, HasDerivAt χ 0 0 ∧ ∀ s, ψ (s + t) = χ s * ψ t) : ψ 1 = ψ 0 := by
  have d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t m => by
    obtain ⟨χ, p, q⟩ := h t m
    rw [← sub_self t] at p
    convert (p.comp_sub_const t t).mul_const (ψ t) using 1
    exacts [funext fun s => by rw [← q, sub_add_cancel], (zero_mul _).symm]
  exact constant_of_has_deriv_right_zero (fun t m => (d t m).continuousAt.continuousWithinAt)
    (fun t m => (d t (Set.Ico_subset_Icc_self m)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
open scoped Matrix.Norms.Operator in
theorem w897828 {n : ℕ} (A : w427199 n ℝ) : w385141 (fun t => (exp (t • A)).map ofReal) (A.map ofReal) :=
  ⟨by simp, fun s t => by
    dsimp only
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)]
    exact Matrix.map_mul (f := ofRealHom), fun l => w240050.w620167.w833574 A (l.comp ofRealAm.toLinearMap.mapMatrix)⟩

variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : w295602 D.n ℝ} {q : ℝ} {x y : w295602 H.n ℝ}
theorem w456469 {y : w295602 D.n ℝ} (hy : y ∈ D.X) {G : ℝ → w427199 D.n ℂ} {Z : w295602 D.n ℂ} (d : w385141 G (ad D.L ℂ Z)) :
    HasDerivAt (fun t => D.w825404 (G t) y) (-(I / 2) * (v337716 D.y₀ ⬝ᵥ w825663 D.L ℂ *ᵥ (E D y)⁻¹ *ᵥ Z)) 0 := by
  obtain ⟨a, -, e⟩ := w964983.P.w667821 w172982 w337615 hy
  simp only [w964983.P.w917342]
  convert w720096 d (by rw [e, w964983.P.w529629 w350410]) using 1
  have k := a.2 ((E D y)⁻¹ *ᵥ Z)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at k
  rw [← k, trace_mul_comm, ← mul_assoc, ← mul_assoc, w964983.P.w529629 w350410, e, w891079]
  generalize (E D y)⁻¹ *ᵥ Z = W
  have t : (D.w046811 D.y₀ ^ 2 * ad D.L ℂ W).trace = 0 := by
    have := congrArg (fun M => ((w825663 D.L ℂ)⁻¹ * M).trace) (show (D.w046811 D.y₀ ^ 2 * ad D.L ℂ W)ᵀ * w825663 D.L ℂ =
      -(w825663 D.L ℂ * (ad D.L ℂ W * D.w046811 D.y₀ ^ 2)) by
        simp only [w063846.w046811, sq, transpose_mul, mul_assoc, w003932, w964983.P.w433438 (w003932 _), mul_neg, neg_mul, neg_neg])
    simp only [mul_neg, trace_neg, nonsing_inv_mul_cancel_left _ _ w964983.P.w450018] at this
    rw [trace_mul_comm, mul_nonsing_inv_cancel_right _ _ w964983.P.w450018, trace_transpose, trace_mul_comm (ad _ _ _)] at this
    linear_combination this / 2
  simp only [w063846.v132842, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, t, smul_eq_mul]
  rw [w063846.w046811]; ring

structure w842049 (H D : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : w295602 D.n ℝ) (q : ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  w684624 : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
  inj : Function.Injective φ.mulVec
  w825663 : φᵀ * w825663 D.L ℝ * φ = q • w825663 H.L ℝ
theorem w709852 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
namespace w842049
variable (h : w842049 H D φ z q)
include h
theorem v930430 (x : w295602 H.n ℝ) : ad D.L ℝ (φ *ᵥ x) *ᵥ z = 0 := by rw [w605519, mulVec_mulVec, h.w684624, zero_mulVec, neg_zero]
theorem w215231 (y : w295602 H.n ℝ) : ad D.L ℝ (φ *ᵥ y + z) * φ = φ * ad H.L ℝ y := by rw [w512220, Matrix.add_mul, h.hom, h.w684624, add_zero]
theorem w392082 (Z : w295602 H.n ℂ) : ad D.L ℂ (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * ad H.L ℂ Z ∧
    ad D.L ℂ (φ.map ofReal *ᵥ Z) *ᵥ v337716 z = 0 := by
  obtain ⟨u, v, rfl⟩ := w883369 Z
  have r : ∀ x, ad D.L ℂ (v337716 (φ *ᵥ x)) * φ.map ofReal = φ.map ofReal * ad H.L ℂ (v337716 x) ∧ ad D.L ℂ (v337716 (φ *ᵥ x)) *ᵥ v337716 z = 0 :=
    fun x => ⟨by rw [w108612, w108612, ← w709852, ← w709852, h.hom], by rw [w108612, ← w801708, h.v930430, w836294, map_zero]⟩
  rw [mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, ← w801708, ← w801708, add_mulVec, smul_mulVec, (r _).2, (r _).2]
  exact ⟨w190283 (r u).1 (w102928 I (r v).1), by simp⟩
theorem w046811 (y : w295602 H.n ℝ) : D.w046811 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.w046811 y := by
  rw [w063846.w046811, w063846.w046811, w108612, w108612, ← w709852, ← w709852, h.w215231]
theorem w824817 (y : w295602 H.n ℝ) : D.w046811 (φ *ᵥ y + z) *ᵥ v337716 z = (0 : ℂ) • v337716 z := by
  rw [w427907, w512220, add_mulVec, h.v930430, w567354, add_zero, w836294, map_zero, zero_smul]
theorem pm (y : w295602 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  w102928 _ (w665977 (w102928 I (h.w046811 y)) (w393643 (h.w046811 y)))
theorem v132842 (y : w295602 H.n ℝ) : D.v132842 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.v132842 y := by
  rw [w063846.v132842, w063846.v132842, ← neg_smul, ← neg_smul]
  exact w102928 _ (w190283 (w102928 I (h.w046811 y)) (w393643 (h.w046811 y)))
theorem e2 (Z : w295602 H.n ℂ) : D.e2 (φ.map ofReal *ᵥ Z) * φ.map ofReal = φ.map ofReal * H.e2 Z :=
  w190283 (w190283 w883966 (h.w392082 Z).1) (w102928 _ (w393643 (h.w392082 Z).1))
omit h in
theorem w545826 (y : w295602 H.n ℝ) : v337716 (φ *ᵥ y + z) = φ.map ofReal *ᵥ v337716 y + v337716 z := by rw [← w801708, w836294, map_add]; rfl
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := w842948 (w190283 (w206999 (h.pm x) (h.pm y)) (w206999 (w665977 w883966 (h.pm x)) (w665977 w883966 (h.pm y))))
    (((w172982 D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((w172982 H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [w063846.co, w063846.co, w545826, mulVec_add, (w766560 (h.w824817 x)).1, w555077 (h.pm x), mulVec_smul, ← w555077 k]
  simp
theorem w034530 : Function.Injective (φ.map ofReal).mulVec := (injective_iff_map_eq_zero (φ.map ofReal).mulVecLin).2 fun Z e => by
  have p : ∀ f : ℂ →ₗ[ℝ] ℝ, (fun i => f (Z i)) = 0 := fun f => h.inj (funext fun i => by
    simpa [mulVec, dotProduct, ← real_smul] using congrArg f (congrFun e i))
  exact funext fun i => Complex.ext (congrFun (p reLm) i) (congrFun (p imLm) i)
theorem v159054 {g : w427199 D.n ℂ} {g' : w427199 H.n ℂ} (e : g * φ.map ofReal = φ.map ofReal * g') (f : g *ᵥ v337716 z = v337716 z) (hy : y ∈ H.X) :
    w165337 D g (φ *ᵥ x + z) (φ *ᵥ y + z) ↔ w165337 H g' x y := by
  rw [w165337, w165337, w545826, w545826, mulVec_add, f, add_sub_add_right_eq_sub, w555077 e, ← mulVec_sub, w555077 (h.v132842 y), h.w034530.eq_iff,
    and_iff_right hy, and_iff_right (h.mem y hy)]
theorem w449960 (y : w295602 H.n ℝ) (Z : w295602 H.n ℂ) : v337716 (φ *ᵥ y + z) ⬝ᵥ w581521.w825663 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = q * (v337716 y ⬝ᵥ w581521.w825663 H.L ℂ *ᵥ Z) := by
  have k : v337716 z ⬝ᵥ w581521.w825663 D.L ℂ *ᵥ φ.map ofReal *ᵥ Z = 0 :=
    w323419 ((dotProductBilin ℂ ℂ (v337716 z)).comp ((w581521.w825663 D.L ℂ).mulVecLin.comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change v337716 z ⬝ᵥ _ *ᵥ _ *ᵥ _ = 0
      rw [← w555077 (h.w392082 u).1, ← neg_eq_zero, ← w519622, (h.w392082 u).2, zero_dotProduct]) Z
  rw [w545826, add_dotProduct, k, add_zero, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w325980, w325980,
    ← transpose_map, ← w709852, ← w709852, h.w825663, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
  congr 2
  exact Matrix.ext fun _ _ => ofReal_mul _ _
theorem w499379 (k : w738794) {f : w295602 D.n ℝ → ℂ} (a : D.w750543 f) : H.w750543 fun y => f (φ *ᵥ y + z) := by
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ w350410)).1 f).1 a
  exact ⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co w350410 hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co w350410 hx))⟩
theorem w414667 (k : w738794) {f : w295602 D.n ℝ → ℂ} (a : f ∈ D.w414667) : (fun y => f (φ *ᵥ y + z)) ∈ H.w414667 := by
  obtain ⟨a, C, c, b⟩ := a
  refine ⟨h.w499379 k a, |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem w744003 : w842049 H (w964983.P.w744003 (h.mem _ w350410)) φ z q := ⟨h.hom, h.w684624, fun y hy => (w964983.P.w088943 _).ge (h.mem y hy), h.inj, h.w825663⟩

variable (cn : w731612) (bs : D.y₀ = φ *ᵥ H.y₀ + z) {a b : ℕ} (w085426 : b * q = a)
include cn bs w085426
theorem v239065 {G : ℝ → w427199 D.n ℂ} {G' : ℝ → w427199 H.n ℂ} {Z : w295602 H.n ℂ} (d : w385141 G (ad D.L ℂ (φ.map ofReal *ᵥ Z))) (d' : w385141 G' (ad H.L ℂ Z))
    (hx : x ∈ H.X) (t : ∀ t ∈ Set.Icc (0 : ℝ) 1, v298013 D (G t) ∧ v298013 H (G' t) ∧ ∃ y, w165337 H (G' t) x y ∧
      w165337 D (G t) (φ *ᵥ x + z) (φ *ᵥ y + z)) : D.w825404 (G 1) (φ *ᵥ x + z) ^ b = H.w825404 (G' 1) x ^ a := by
  have := w220534 (ψ := fun t => D.w825404 (G t) (φ *ᵥ x + z) ^ b / H.w825404 (G' t) x ^ a) fun s m => by
    obtain ⟨p, p', y, r', r⟩ := t s m
    refine ⟨fun t => D.w825404 (G t) (φ *ᵥ y + z) ^ b / H.w825404 (G' t) y ^ a, ?_, fun u => by
      rw [d.2.1, d'.2.1, ((cn D).1 _ p _ (h.mem x hx) _ r).2.1, ((cn H).1 _ p' _ hx _ r').2.1, mul_pow, mul_pow, mul_div_mul_comm]⟩
    have e := w964983.P.w827375 cn r'.1
    convert ((w456469 r.1 d).fun_pow b).fun_div ((w456469 r'.1 d').fun_pow a) (by simp [d'.1, e]) using 1
    have k : E D (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * E H y := by rw [E, bs, h.co w350410 r'.1]; exact h.e2 _
    rw [w555077 (w842948 k (w964983.P.w667821 w172982 w337615 r.1).1.1 (w964983.P.w667821 w172982 w337615 r'.1).1.1), bs, h.w449960, d.1, d'.1, e,
      w964983.P.w827375 cn r.1, show (a : ℂ) = b * q by exact_mod_cast w085426.symm]
    ring
  obtain ⟨-, p', y, r', -⟩ := t 1 ⟨zero_le_one, le_rfl⟩
  simp only [d.1, d'.1, w964983.P.w827375 cn hx, w964983.P.w827375 cn (h.mem x hx), one_pow, div_one] at this
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((cn H).1 _ p' _ hx _ r').1)).1 this
end w842049
end w581521.w569026.w544176
