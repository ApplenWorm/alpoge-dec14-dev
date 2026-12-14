import P.M11771
import P.M20678
import P.M27385
import P.M34245
import P.M54198
import P.M14486
import P.M64650

set_option autoImplicit false
noncomputable section
namespace w174642.w484517
open Matrix Complex v805736 Finset w174642.B w174642.w370419
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

open w810138 (toC w596062 w237774 co w840275 w199037 slice w073643 w805591)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ w005195 y : Matrix κ κ ℂ}
def v921748 (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem w463943 {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem w147144 (s : Y * Y = -1) : v921748 Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem v921748.mul (h : v921748 Y A) (h' : v921748 Y A') : A * A' = 0 := w463943 ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + w005195 = y) (p : v921748 Y₀ w005195) (q : v921748 (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    v921748 Y₀ A ↔ v921748 Y ((1 + ξ) * A * (1 - ξ)) := by
  have w087246 : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have w105579 : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have w464246 : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, w087246, w105579, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have w780697 := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [w464246, mul_neg, ← mul_assoc, w464246, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, v921748 Y₀ A ↔ v921748 Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, w780697.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, w780697.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, v921748 Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ w005195, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ w005195, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := w780697.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have w674330 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ w674330).mul_left_inj, (IsUnit.of_mul_eq_one _ w674330).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem w128584 (A B : v460876 g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev w732858 (L : w148367 n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : v748001 L J₀ g m)
theorem w397020 (x : Fin n → ℝ) : toC (w258383 ℝ c x) = w258383 ℂ c fun i => x i := by
  ext p q; simp [toC, w698773, Matrix.sum_apply]
theorem w510786 (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.v463679 x) * w258383 ℂ c v - w258383 ℂ c v * toC (c.v463679 x) = (2 : ℂ) • w258383 ℂ c (w732858 L x *ᵥ v) := by
  have e : toC (c.v463679 x) = w258383 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + w982633 ℂ c fun i => c.t i := by
    ext p q; simp [toC, w290572, w698773, w232181, Matrix.sum_apply, mul_sum, mul_assoc]
  have := w139012 c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, w945512, map_smul (w447472 L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem w594575 {τ : w300491 g} (h : τ ∈ w499241 g) : toC (w040329 τ) * toC (w040329 τ) = -1 := by
  rw [← w128584, ((w810138.w550940 g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem w277616 {τ : w300491 g} {x : Fin n → ℝ} (o : c.w878349 τ x) (v : Fin n → ℂ) :
    v921748 (toC (w040329 τ)) (w258383 ℂ c v) ↔ w732858 L x *ᵥ v = I • v := by
  rw [w147144 (w594575 o.1.1), o.2, w510786, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (w884941 c).eq_iff]

def w240417 (L : w148367 n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem w037606 {ζ : Fin n → ℂ} (h : w258383 ℂ c ζ * w258383 ℂ c ζ = 0) (v : Fin n → ℂ) :
    w258383 ℂ c (w240417 L ζ *ᵥ v) = (1 + w258383 ℂ c ζ) * w258383 ℂ c v * (1 - w258383 ℂ c ζ) := by
  rw [w240417, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, w566162 c ζ (_ *ᵥ _),
    w566162]
  generalize w258383 ℂ c ζ = ξ at h
  generalize w258383 ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : w300491 g} (hs : s ∈ slice c.v674267 c.τ₀) : s.IsSymm ∧ ∃ ζ w005195, w258383 ℂ c ζ = w596062 c.τ₀ s ∧
    w596062 c.τ₀ s + w005195 = toC (w237774 c.τ₀ s) ∧ v921748 (toC (w040329 c.τ₀)) w005195 ∧ v921748 (-toC (w040329 c.τ₀)) (w596062 c.τ₀ s) ∧
      w732858 L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := w481098 c w810138.w550940
  obtain ⟨a1, -, -, a2⟩ := w810138.w070936 g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((w810138.w764068 g _).2.1 _ (v620471 w810138.w890549 o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (w834791 w810138.w550940 o).le ⟨s2, (a1 s s1).2⟩
  have w464246 : toC (w040329 c.τ₀) * toC (w237774 c.τ₀ s) + toC (w237774 c.τ₀ s) * toC (w040329 c.τ₀) = 0 := by
    rw [← w128584, ← w128584]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have w087246 : toC (w040329 c.τ₀) * w596062 c.τ₀ s = -(I • w596062 c.τ₀ s) := by
    rw [w596062, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (w418758.w046573 c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (w040329 c.τ₀) * (w596062 c.τ₀ s).map (starRingEnd ℂ) = I • (w596062 c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : v460876 g ℂ => M.map (starRingEnd ℂ)) w087246
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : w596062 c.τ₀ s + (w596062 c.τ₀ s).map (starRingEnd ℂ) = toC (w237774 c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := w510786 c J₀ fun i => η i
  rw [← w397020, e, ← o.2, ← e1] at b
  have e2 := (w397020 c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := w510786 c J₀
  rw [← e1] at w464246 ⊢
  rw [← o.2] at io
  generalize (w596062 c.τ₀ s).map (starRingEnd ℂ) = w005195 at *
  generalize w596062 c.τ₀ s = ξ at *
  generalize toC (w040329 c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(w005195 * Y + I • w005195) := by
    rw [mul_add, add_mul, w087246, p1] at w464246
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans w464246)
  have z0 : ξ * Y - I • ξ = 0 := w463943 ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, w087246, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have w105579 := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : w258383 ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • w732858 L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, w087246, w105579, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (w005195 p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, w005195, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, w087246, neg_neg], by rw [mul_neg, w105579]⟩, w884941 c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, w087246, w105579, two_smul, sub_eq_add_neg]

theorem w667821 {τ : w300491 g} {x : Fin n → ℝ} (o : c.w878349 τ x) : co c.τ₀ τ ∈ slice c.v674267 c.τ₀ ∧ ∀ ζ, w258383 ℂ c ζ = w596062 c.τ₀ (co c.τ₀ τ) →
    w240417 L ζ * w240417 L (-ζ) = 1 ∧ ∀ v, w732858 L J₀ *ᵥ v = I • v ↔ w732858 L x *ᵥ w240417 L ζ *ᵥ v = I • w240417 L ζ *ᵥ v := by
  have w012489 := w481098 c w810138.w550940
  obtain ⟨w962180, e, -⟩ := (w810138.w764068 g _).2.1 _ (v620471 w810138.w890549 w012489)
  have hs := (w810138.w322059 g _ _ w962180 τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, w005195, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (w810138.w083142 g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (w810138.w070936 g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨w307637 fun u v => congrArg _ (w884941 c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, w037606 z, w037606 (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize w258383 ℂ c ζ = ξ at z
    have w674330 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, w674330, one_mul, mul_assoc, w674330, mul_one]
  · rw [← w277616 w012489, ← w277616 o, w037606 z, r]
    exact move e1 p q a1 a2

end w174642.w484517
