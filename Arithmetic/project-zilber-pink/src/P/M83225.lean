import P.M47911
import P.M92669
import P.M88500

set_option autoImplicit false
noncomputable section
namespace w581521.N.w019269
open Matrix Complex Filter Topology w581521.w063846 w174642.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def w508730 (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def w863079 (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem w508730.const (C : Matrix κ κ ℂ) : w508730 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem w863079.const (C : κ → ℂ) : w863079 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem w508730.add (h : w508730 𝓡 A) (k : w508730 𝓡 B) : w508730 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem w508730.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : w508730 𝓡 A) : w508730 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem w863079.smul (c : ℂ) (h : w863079 𝓡 v) : w863079 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem w863079.v480196 (h : w863079 𝓡 v) : w863079 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem w508730.v159054 (h : w508730 𝓡 A) : w508730 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem w496204 [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem w508730.mul [Fintype κ] (h : w508730 𝓡 A) (k : w508730 𝓡 B) : w508730 𝓡 fun x => A x * B x := fun i j => w496204 (h i) fun l => k l j
theorem w508730.v481252 [Fintype κ] (h : w508730 𝓡 A) (k : w863079 𝓡 v) : w863079 𝓡 fun x => A x *ᵥ v x := fun i => w496204 (h i) k
theorem w863079.v714144 [Fintype ι] {c : X → ι → ℂ} (h : w863079 𝓡 c) (ξ : ι → κ → ℂ) : w863079 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact w496204 h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem w863079.ad {D : w063846} {v : X → w295602 D.n ℂ} (h : w863079 𝓡 v) : w508730 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [w581521.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact w496204 h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem w863079.e2 {D : w063846} {v : X → w295602 D.n ℂ} (h : w863079 𝓡 v) : w508730 𝓡 fun x => D.e2 (v x) := by
  simp only [w063846.e2, pow_two]
  exact ((w508730.const 1).add h.ad).add (w508730.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def w356276 (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem w402188 {x : E} {v : E → κ → ℂ} : w863079 (w356276 x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem w508730.w464246 {x : E} {A : E → κ → κ → ℂ} (h : w508730 (w356276 x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => w402188.1 (h i)
theorem v460242 {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def w693447 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def v729306 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem w200230 (h : X * A = -I • X) : X * w693447 A = X ∧ X * v729306 A = 0 := by
  have := I_mul_I
  simp only [w693447, v729306, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem w127223 (h : X * A = I • X) : X * v729306 A = X := by
  have := I_mul_I
  simp only [v729306, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem w984045 (h : A *ᵥ v = I • v) : v729306 A *ᵥ v = v := by
  have := I_mul_I
  simp only [v729306, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem w122675 (h : A *ᵥ v = 0) : w693447 A *ᵥ v = 0 := by
  simp only [w693447, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem w812872 (h : A * X = X * E) : w693447 A * X = X * w693447 E := by
  simp only [w693447, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem w011492 (A : Matrix κ κ ℂ) : I • (v729306 A - w693447 A) = A := by
  have := I_mul_I
  rw [v729306, w693447]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem w700150 : w693447 A * A = -I • w693447 A := by
  have := I_mul_I
  rw [w693447, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem w144235 : v729306 A * A = I • v729306 A := by
  have := I_mul_I
  rw [v729306, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem w638569 : w693447 A * w693447 A = w693447 A := (w200230 (w700150 h)).1
theorem v407508 (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem w948121 (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem w466634 (e : w693447 A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← w812872 rfl, w700150 h, smul_mulVec]
omit h
theorem w876437 {w472213 w437522 w765278 w392597 C : Matrix κ κ ℂ} (h1 : w437522 * w392597 = w437522) (h2 : w392597 * w437522 = w392597) (h3 : w765278 * w472213 = w472213) (h4 : w472213 * w765278 = w765278)
    (a : w392597 * w765278 = 0) (b : w765278 * w765278 = w765278) (c : w392597 * w392597 = w392597)
    (e : C = (w765278 - w392597) * (w472213 - w437522) - (w472213 - w437522) * (w765278 - w392597) - (w472213 - w437522) + (w765278 - w392597)) :
    (w765278 - w392597) * C - C * (w765278 - w392597) = C + C := by
  have e1 : w392597 * w472213 = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : w437522 * w765278 = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = w472213 * w392597 - w765278 * w437522 := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * w392597 - b * w437522 - e1 * w392597 + a * w437522 - w472213 * a + w765278 * e2 + w472213 * c - w765278 * h1
theorem w700275 (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem w165959 (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : w063846} {a b : w295602 D.n ℂ}
theorem w463943 : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem w304938 {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (w447472 D.L R)).2 fun _ => w128633 D.mem
theorem w567354 {R : Type} [Field R] [CharZero R] (x : w295602 D.n R) : ad D.L R x *ᵥ x = 0 :=
  w128633 D.mem (by rw [w343292, sub_self])
theorem w518331 (a : w295602 D.n ℂ) : (w693447 (ad D.L ℂ a))ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * v729306 (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * w825663 D.L ℂ = w825663 D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (w650301 a)
  rw [show (w693447 (ad D.L ℂ a))ᵀ = w693447 (ad D.L ℂ a)ᵀ by simp only [w693447, transpose_smul, transpose_sub, transpose_pow], w812872 t,
    w693447, v729306, neg_sq]
  congr 1
  module

theorem w392085 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : w693447 (ad D.L ℂ a) * w693447 (ad D.L ℂ b) = w693447 (ad D.L ℂ a))
    (h2 : w693447 (ad D.L ℂ b) * w693447 (ad D.L ℂ a) = w693447 (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, w693447 (ad D.L ℂ a) * w693447 (ad D.L ℂ b) = w693447 (ad D.L ℂ a) → v729306 (ad D.L ℂ b) * v729306 (ad D.L ℂ a) = v729306 (ad D.L ℂ a) :=
    fun h => w700275 (w084195 D.mem) (by rw [← mul_assoc, ← w518331, mul_assoc, ← w518331, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (w948121 hb (w304938 ?_) w463943.1)
  have e := w876437 h1 h2 (t h1) (t h2) (w200230 (w700150 hb)).2 (w127223 (w144235 hb)) (w638569 hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [w945512 (_ - _), map_sub, map_smul, ← w945512 (_ *ᵥ _), w343292, w945512 (_ - _), map_sub, ← w945512, ← w945512]
      have w986238 := w011492 (ad D.L ℂ a)
      have w779527 := w011492 (ad D.L ℂ b)
      generalize v729306 (ad D.L ℂ a) - w693447 (ad D.L ℂ a) = S at *
      generalize v729306 (ad D.L ℂ b) - w693447 (ad D.L ℂ b) = T at *
      rw [← w986238, ← w779527]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [w343292, w945512 (_ • _), map_smul, ← w945512]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← w011492 (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem w833793 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : w693447 (ad D.L ℂ b) *ᵥ a = 0) :
    w693447 (ad D.L ℂ b) * ad D.L ℂ a * w693447 (ad D.L ℂ b) = w693447 (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [w693447, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (w447472 D.L ℂ) h
  rw [map_smul, ← w945512, ← w945512, w343292 b (_ *ᵥ _)] at e
  have k := v407508 hb (X := w693447 (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, w700150 hb, smul_mul_assoc, mul_smul_comm]
    module) w463943.2
  rw [w343292, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, w700150 hb, smul_mul_assoc] at k
  exact (w200230 k.symm).1

theorem w626825 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : w693447 (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * w693447 (ad D.L ℂ b) = 0 := by
  have e := congrArg (w447472 D.L ℂ) (w466634 hb h)
  rw [map_smul, ← w945512, ← w945512, w343292] at e
  refine w307637 fun _ v => congrArg _ ((w948121 hb ?_ w463943.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← w812872 rfl, w700150 hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem w307075 (y : w295602 D.n ℝ) : D.w046811 y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [w046811, v337716, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem w241452 {y : w295602 D.n ℝ} (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w778835 {y : w295602 D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (v337716 y) ^ 3 = -ad D.L ℂ (v337716 y) := by
  have := congrArg ofRealHom.mapMatrix (w241452 h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (w307075 y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : w427199 D.n R}
theorem w069774 : v298013 D (1 : w427199 D.n R) := ⟨by simp, fun x => by simp⟩
theorem w165106 (h : v298013 D g) (k : v298013 D g') : v298013 D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem v449048 (h : v298013 D g) (i : g * g' = 1) : v298013 D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem w617032 (h : v298013 D g) : gᵀ * w825663 D.L R * g = w825663 D.L R := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem w005828 {x : w295602 D.n ℝ} (h : x ∈ D.X) : w165337 D 1 x x := ⟨h, by simp⟩

theorem w601178 {y₀ y₁ : w295602 D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : w427199 D.n ℂ} (u : v298013 D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ v337716 y₀ = 0) :
    w165337 D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := w833793 (w778835 h₁) e
  have q : _ = k * D.pm y₀ := w812872 (u.2 (v337716 y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := w638569 (w778835 h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := w638569 (w778835 h₁)
  have g1 : D.pm y₁ * w693447 (ad D.L ℂ (k *ᵥ v337716 y₀)) * D.pm y₁ = D.pm y₁ * w693447 (ad D.L ℂ (k *ᵥ v337716 y₀)) := by
    generalize ad D.L ℂ (k *ᵥ v337716 y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [w693447, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices w693447 (ad D.L ℂ (k *ᵥ v337716 y₀)) * D.pm y₁ = w693447 (ad D.L ℂ (k *ᵥ v337716 y₀)) ∧
      D.pm y₁ * w693447 (ad D.L ℂ (k *ᵥ v337716 y₀)) = D.pm y₁ from ⟨h₁, w984045 (w392085 (w778835 h₁) this.1 this.2)⟩
  generalize w693447 (ad D.L ℂ (k *ᵥ v337716 y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := w700275 d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', w165959 d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end w581521.N.w019269
