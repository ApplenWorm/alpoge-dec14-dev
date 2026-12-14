import P.M27722
import P.M82318
import P.M51786

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962 w608761)
open w240050.Ab (w821142 w889202)
open v783488.w851393 (w243478 w843047 w959996)
open scoped ComplexOrder
variable {D : w063846} {y : w295602 D.n ℝ} {x : w295602 D.n ℂ}

theorem w221382 (Z a : w295602 D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (w101144 (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (w600122 _ Z))
theorem w084940 (y : w295602 D.n ℝ) (a : w295602 D.n ℂ) : star (D.w046811 y *ᵥ a) = D.w046811 y *ᵥ star a := by rw [w063846.w046811, w221382, w964983.P.w011009]
theorem w886016 (y : w295602 D.n ℝ) (a : w295602 D.n ℂ) : star (D.v132842 y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [w843047, w243478, star_neg, star_smul, star_add, w084940, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem w545984 (Z a : w295602 D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, w221382, star_inv₀, star_ofNat]
theorem w405505 (h : w176945 D x) : w176945 D (star x) := fun y hy => by rw [← w084940, h y hy, star_zero]
theorem w727630 (h : w176945 D x) (e : star x ⬝ᵥ w825663 D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (w444814 D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.w569409 D.y₀) = -(w825663 D.L ℂ * (1 + (D.w046811 D.y₀ ^ 2 + D.w046811 D.y₀ ^ 2))) := by
    rw [w063846.w569409, two_smul, w063846.w046811, w108612, w325980]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ w964983.P.w350410, e] at this

theorem w395834 : w864606 := fun D x h => by
  obtain ⟨e, w140793⟩ := w240050.w620167.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → w176945 D x := fun x h y hy => by
    have := w240050.w620167.w001567 w140793 w964983.P.w350410 (neg_ne_zero.2 I_ne_zero) w240050.w620167.w476498 (fun w m => m.self_of_nhdsWithin w964983.P.w350410) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [w243478, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [w063846.w046811, ← w240050.w620167.w082389 w140793 hy, ← ((w240050.w620167.w720830 D e w140793).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ w405505 (k _ fun y hy => by rw [← w886016, h y hy, star_zero])

theorem w364621 (c : v783488.w122178 D) (h : y ∈ D.X) {f : w240050.w585939 D} (a : w608761 D f y) : ContinuousWithinAt f D.X y :=
  (((w821142 c h).1 a).continuousAt.comp_continuousWithinAt (c.w464246.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem v434556 (w059456 : F.w406020) {f : w240050.w585939 D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.w296332 x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((w059456 D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, w889875⟩)
  have s : {x' ∈ D.v460018 ⊤ x | D.w296332 x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem w045181 (ch : N.w722121) (w109143 : N.w781405) (w059456 : F.w406020) (w613781 : w316072) : w221513 := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((w964983.P.w442278.comp w964983.P.w836294).const_smul I).sub ((w964983.P.w442278.comp w964983.P.w836294).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => v434556 w059456 (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (w364621 K.tow122178 p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (w964983.P.E D x' *ᵥ z) := fun z x' p => by
    rw [w545984, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (w101144 (starRingEnd ℂ) _ _).symm
  have z := fun z => w613781 _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.v132842 D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (w821142 K.tow122178 m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : v783488.w690583.w841018 ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (v783488.w690583.v957874 (K.B.map star).mulVecLin u)
      ((((v783488.w690583.w841018.const 1).add a).add (a.v728589.smul (2 : ℂ)⁻¹)).v481252 analyticAt_const).differentiableAt)
    ((((w889202 K.tow122178 m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.v132842 D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (w964983.P.w171605 ch w109143 (K.bij.1 v p.2).1).a, ← mulVec_mulVec, w886016, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, w176945 D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (w820043.v078602 m (fun i => w820043.mul m ⟨o i, rfl⟩ (w820043.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (w820043.v665726 m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (w964983.P.w450018 (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : w176945 D W := w395834 D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ fun u => by
    have i := w964983.P.w171605 ch w109143 p
    have := z ((w964983.P.E D x')⁻¹ *ᵥ D.v132842 x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      w886016, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (v783488.w505966.w201046 x' W u).symm.trans this))
  rw [w727630 w ((w198395 _ _).trans (k' _ (w405505 w))), zero_vecMul]

end w581521.w704916.P
