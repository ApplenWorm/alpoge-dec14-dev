import P.M57049
import P.M84421
import P.M67993
import P.M08397

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w620167
open Matrix Complex Filter Topology w581521.L
open NormedSpace (exp)
variable {D : w063846} {e : w427199 D.n ℝ} {y : w295602 D.n ℝ}

theorem v405800 (a w : w295602 D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (w084195 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (w825663 D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * w825663 D.L ℂ =
      w825663 D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * w003932 (L := D.L) a -
      (ad D.L ℂ w)ᵀ * w003932 (L := D.L) a * ad D.L ℂ a + w003932 (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (w825663 D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem w966848 {n : ℕ} (i : Fin n) : (Pi.single i 1 : w295602 n ℂ) = v337716 (Pi.single i 1) := funext fun j => by
  simp [v337716, Pi.single_apply, apply_ite ofReal]
theorem w242444 {u v : ℝ → w295602 D.n ℂ} {u' v' : w295602 D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem v807956 {P : w295602 D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (v337716 x)) (Z : w295602 D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → w295602 D.n ℂ, u 0 = v337716 x ∧ HasDerivAt u (ad D.L ℂ (v337716 Z) *ᵥ v337716 x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => v337716 (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (w287158 _ x (w228811 _)).congr_deriv (w427907 Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((w986255 _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← w758509]; exact w421469 _ m.1⟩).eventually m.2⟩
variable (y) in
def w189449 : Set (w295602 D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (v337716 x) *ᵥ w + ad D.L ℂ (v337716 x) *ᵥ ad D.L ℂ (v337716 x) *ᵥ w = 0}
theorem w476498 (Z : w295602 D.n ℝ) : ∀ w ∈ w189449 y, ad D.L ℂ (v337716 Z) *ᵥ w ∈ w189449 y := fun w m =>
  (v807956 (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := w242444 d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (w242444 d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (v337716 Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, w343292, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem w448378 {g : w427199 D.n ℂ} (a : N.v298013 D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.w165337 D g x x) (Z : w295602 D.n ℝ) :
    g *ᵥ v337716 Z - v337716 Z ∈ w189449 y := by
  refine (v807956 (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact w938593.wt (w906345 (w915505 m.1)) (by rw [w938593, ← w957593]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (v337716 Z) *ᵥ v337716 x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((w242444 d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ v337716 Z - v337716 Z)) (v388482 (w906345 (w915505 m)) (W := ad D.L ℂ (v337716 x - g *ᵥ v337716 x)) (by
    rw [← w661537, v926915, smul_mulVec, z, w846479])).2.1
  have r : I • ad D.L ℂ (v337716 x) *ᵥ ad D.L ℂ (g *ᵥ v337716 Z - v337716 Z) *ᵥ g *ᵥ v337716 x = -(ad D.L ℂ (g *ᵥ v337716 Z - v337716 Z) *ᵥ g *ᵥ v337716 x) := by
    have z := congrArg (ad D.L ℂ (v337716 Z) *ᵥ ·) z
    simp only [w343292, w550753, w954675.w059037 a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ v337716 Z - v337716 Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ v337716 x = ad D.L ℂ (v337716 x - g *ᵥ v337716 x) *ᵥ w - ad D.L ℂ (v337716 x) *ᵥ w by
    rw [w550753, sub_mulVec, w605519 w]; abel] at r
  have r := congrArg (ad D.L ℂ (v337716 x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (w178239 (w915505 m))
  simp only [w415392, v926915, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (v337716 x - g *ᵥ v337716 x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (v337716 x) *ᵥ q + I • ad D.L ℂ (v337716 x) *ᵥ ad D.L ℂ (v337716 x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : w705121 D e)
include h
theorem w879939 : w823596 D (e.map ofReal) := (v276023 h).map ofRealHom
theorem w001567 (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (w295602 D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (v337716 Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (v337716 y) *ᵥ w + ad D.L ℂ (v337716 y) *ᵥ ad D.L ℂ (v337716 y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (w295602 D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, w228811 _ v ⬝ᵥ w825663 D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (v337716 y) * ad D.L ℂ w) +
      ad D.L ℂ (v337716 y) * ad D.L ℂ (v337716 y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, w605519 w, w966848, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, v405800, add_zero, trace_smul, trace_zero, ← w891079] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : v424036 D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (w062206 (w915505 hy)).1.le ((w770728 hy).ge p)
    obtain ⟨Y, -, r, -⟩ := w858976 (w915505 hy) q
    exact r ▸ (N.w303720.w638194.1 _ _).2.1 S (fun v a w p => by
      rw [← w836294, ← w427907, w063846.w046811, w519622, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (w084195 D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (w879939 h).w825663, ← mulVec_mulVec]
theorem w082389 (hy : y ∈ D.X) : e.map ofReal *ᵥ v337716 y = v337716 y := by rw [← w801708, h.1 y hy]
theorem w440131 (hy : y ∈ D.X) : e.map ofReal * D.v132842 y = D.v132842 y := by
  rw [w063846.v132842, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, w063846.w046811, ← (w879939 h).ad, w082389 h hy]
theorem w391106 (c : w773707 D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := w440131 h m'
  have w879939 := w879939 h
  have w392112 : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [v728589 h]; rfl)
  have id := fun W => w001567 h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : w823596 D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * w879939 (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : w823596 D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.v132842 c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.v132842 c.y).map c.σ - g * o - i' * (D.v132842 c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (v337716 Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [w063846.v132842, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        w063846.w046811, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, w392112] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - w879939.v473848 c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem w720830 : w348088 := fun D e h => ⟨v728589 h, fun x => ⟨((w879939 h).ad x).symm, (w879939 h x).trans ((w879939 h).ad x).symm⟩, w391106 h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.w165337, N.w165337, ← w082389 h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (w879939 h _)).add_left ((Commute.pow_left (w879939 h _) 2).smul_left _)
    have k : ∀ g, D.v132842 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.v132842 D.y₀ =
        D.v132842 D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.v132842 D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.v132842 D.y₀ * g * c * D.v132842 D.y₀ - D.v132842 D.y₀ * g * D.e2 (D.co D.y₀ y) * w440131 h w347119
    rw [w063846.w825404, w063846.w825404, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, w966848]
      exact w001567 h hy (neg_ne_zero.2 I_ne_zero) w476498 (fun w m => m.self_of_nhdsWithin hy) _ (w448378 a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * w825663 D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (w084195 D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, w954675.w825663 a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (w879939 h).w825663, ← mul_assoc, ← transpose_mul, z]⟩⟩

end w581521.w240050.w620167
