import P.M07053
import P.M13252
import P.M31669
import P.M62028
import P.M13423
import P.M58449
import P.M72858

set_option autoImplicit false
noncomputable section
namespace w581521.v855993
open Matrix Complex w581521.L
open NormedSpace (exp)
open W (w997872 w093127)
open w926680 (v508713 v974390 w770535)
open w964983 (w379299)
open scoped ComplexOrder

section
variable {n : ℕ} {L : w148367 n} {y : w295602 n ℝ} {g : w427199 n ℝ}
theorem w786746 {R : Type} [CommRing R] {g g' : w427199 n R} (h : w954675 L g) (e : g * g' = 1) (u v : w295602 n R) :
    (g *ᵥ u) ⬝ᵥ w825663 L R *ᵥ g *ᵥ v = u ⬝ᵥ w825663 L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.w825663 e]
abbrev w040329 : w427199 n ℝ →+* w427199 n ℂ := ofRealHom.mapMatrix
theorem w784795 : Function.Injective (w040329 (n := n)) := Matrix.map_injective ofReal_injective
theorem w335500 (A : w427199 n ℝ) : (w040329 A)ᴴ = w040329 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem w820615 (A : w427199 n ℝ) : (w040329 A).map (starRingEnd ℂ) = w040329 A := Matrix.ext fun _ _ => conj_ofReal _
theorem w083909 (A : w427199 n ℂ) (v : w295602 n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem w221382 (x : w295602 n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem v029958 {x : w295602 n ℂ} (h : star x = x) : ∃ a, x = v337716 a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem w358545 (a : w295602 n ℝ) : w040329 (exp (ad L ℝ a)) = exp (ad L ℂ (v337716 a)) := by
  rw [w108612]; exact w241497 ofRealHom continuous_ofReal _
theorem w302944 (h : w954675 L g) : w954675 L (w040329 g) := fun x => by
  have e : ∀ a, w040329 g * ad L ℂ (v337716 a) = ad L ℂ (w040329 g *ᵥ v337716 a) * w040329 g := fun a => by
    rw [show w040329 g *ᵥ v337716 a = _ from (w801708 g a).symm, w108612, w108612]
    exact (map_mul w040329 _ _).symm.trans ((congrArg w040329 (h a)).trans (map_mul w040329 _ _))
  have : x = v337716 (fun i => (x i).re) + I • v337716 fun i => (x i).im := funext fun i => by simp [v337716, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem w382357 (h : w954675 L g) (a b : w295602 n ℂ) : w040329 g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (w040329 g *ᵥ star a) *ᵥ w040329 g *ᵥ star b := by
  rw [w083909, w221382, (w302944 h).w059037]
theorem w867115 (e : g * g = 1) (v : w295602 n ℂ) : w040329 g *ᵥ star (w040329 g *ᵥ star v) = v := by
  rw [w083909, w820615, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem w205026 (h : w954675 L g) {w : w295602 n ℂ} (e : w040329 g *ᵥ star w = w) :
    w040329 g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * w040329 g := by
  rw [w241497 _ continuous_conj, w221382]
  exact w993479 (by rw [w302944 h, e])
variable (h : y ∈ w715738 L)
include h
theorem w219980 : (w040329 (w814766 L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := w450089 (w396750 h) (T := 1) (by simp)
  rw [q, map_mul, ← w335500]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map w040329))
theorem w107538 {c : w427199 n ℂ} (a : w954675 L c) (d : v593690 c) {ψ : ℂ → ℂ} (p : ∀ a ∈ w820043 c, ∀ b ∈ w820043 c, ψ (a * b) = ψ a + ψ b) (m : w954675 L g)
    (e : g * g = 1) (t : ∀ a ∈ w820043 c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ w040329 g *ᵥ star v = b • w040329 g *ᵥ star v) :
    ∃ Z, w040329 g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := w249014 c ψ
  obtain ⟨Z, rfl⟩ := w492796 h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, w512220])
    (fun u v => by rw [w512220]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.w059037, ex, ev, w758509, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, w758509, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, w304938 h (mulVec_injective (funext fun v => ?_)), fun s v ev => w790402 (q s v ev)⟩
  rw [← w867115 e v, ← w382357 m]
  refine d (fun v => w040329 g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ w040329 g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, w747348, w583709⟩ := t s hs
  rw [q _ _ ev, q _ _ (w583709 v ev), w747348, star_smul, mulVec_smul]
theorem w159964 {Z₀ : w295602 n ℂ} (t : w040329 (w178655 L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ v337716 y = v337716 y) :
    ∃ x, exp (ad L ℂ Z₀) = w040329 (exp (ad L ℝ x)) := by
  have m := w582246 h.1
  have H : ∀ Z, w040329 (w178655 L y) *ᵥ star Z = Z → star Z ⬝ᵥ w040329 (w814766 L y) *ᵥ Z = -(Z ⬝ᵥ w825663 L ℂ *ᵥ Z) := fun Z e => by
    rw [w814766, ← w220697 h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show w040329 (w178655 L y)ᵀ = (w040329 (w178655 L y))ᵀ from rfl, vecMul_transpose, e, w325980]
    rfl
  obtain ⟨Z, ⟨w617143, w020316, w209388⟩, w544947⟩ := (w888493 (w219980 h) (-(Z₀ ⬝ᵥ w825663 L ℂ *ᵥ Z₀)).re (S := {Z | w040329 (w178655 L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ w825663 L ℂ *ᵥ Z = Z₀ ⬝ᵥ w825663 L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (w681559.comp (w447472 L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (v337716 y ⬝ᵥ w825663 L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ v337716 y := ⟨_, rfl⟩
  have w247127 : w040329 (w178655 L y) *ᵥ star w = w := by
    rw [hw, w382357 m, w617143, show star (v337716 y) = v337716 y from funext fun _ => conj_ofReal _,
      show w040329 _ *ᵥ v337716 y = _ from (w801708 _ y).symm, w805931]
  have w187560 : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (w206903 Z).w059037, w790402 (a := 0) (by rw [w567354, zero_smul]), w020316, f, Complex.exp_zero, one_smul]
  have := w057009 (ad L ℂ w) 0 1 ⟨⟨fun M => (v337716 y ⬝ᵥ w825663 L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← w758509]
    have i := w755093 (ad L ℂ ((s : ℂ) • w))
    have a := w206903 (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (v337716 y ⬝ᵥ w825663 L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (w544947 ⟨?_, ?_, (w786746 a i _ _).trans w209388⟩)
    · rw [w083909, mulVec_mulVec, w205026 m (by rw [star_smul, mulVec_smul, w247127]; simp), ← mulVec_mulVec, w617143]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← w993479 (a Z), ← w993479 (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [w206903 Z, mulVec_smul, w187560]), mul_assoc, i, mul_one, w020316]
  have w579066 : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((w219980 h).dotProduct_mulVec_pos o)).1
    change (v337716 y ⬝ᵥ w825663 L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, w605519, mulVec_neg, dotProduct_neg, ← w519622, ← hw] at this
    rw [H w w247127, neg_re, this] at p
    simp at p
  have w574720 : w040329 (w178655 L y) *ᵥ Z = Z := by
    have : w040329 (ad L ℝ y) *ᵥ Z = 0 := by rw [show w040329 _ = _ from (w108612 y).symm, w605519, ← hw, w579066, neg_zero]
    simp only [w178655, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := v029958 (x := Z) (by have := w867115 (w310680 h.1) (star Z); rwa [star_star, w574720, w617143, eq_comm] at this)
  exact ⟨x, w020316.symm.trans (w358545 x).symm⟩
end

variable {D : w063846} (gp : v508713) {x x' : w295602 D.n ℝ} {g : w427199 D.n ℝ}
theorem v749107 (h : x ∈ D.X) : x ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w564210 (x v : w295602 D.n ℝ) : w770535 D x v = -(v ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem w816698 (h : x ∈ D.X) {v : w295602 D.n ℝ} (l : w770535 D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((w396750 (v749107 h)).dotProduct_mulVec_pos o).not_ge l
theorem w562004 {g' : w427199 D.n ℝ} (a : w379299 D g) (b : w379299 D g') : w379299 D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, w954675.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem w737700 (h : x ∈ D.X) {v : w295602 D.n ℝ} (p : v ∈ D.pp x) : w178655 D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, w993479 (((w383314 (v749107 h) w).v034485 (v749107 h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, w805931]
include gp
theorem w869558 (h : x ∈ D.X) : w379299 D (w178655 D.L x) := ⟨⟨isUnit_det_of_right_inverse (w310680 (v749107 h).1), w582246 (v749107 h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [w737700 h p, ← w846479]; exact w421469 _ h⟩
theorem v062926 (h : x ∈ D.X) (h' : x' ∈ D.X) (e : w178655 D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, w755921 ((u _ (w869558 gp h) e w805931).symm.trans (w383314 (v749107 h) w)), w611040, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    w770535 D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ w825663 D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← w512220, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [w564210, w737700 h (Submodule.smul_mem _ _ p), ← w786746 (w206903 ((2⁻¹ : ℝ) • v)) (w755093 _), ← e, mulVec_mulVec x, w755093,
    one_mulVec, w198395]
theorem v709014 (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ w825663 D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := w786746 (w206903 (L := D.L) v) (w755093 _)
  have w456038 := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := w421469 v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have w475049 := k m m
  have w303567 := w786746 (w582246 (v749107 h).1) (w310680 (v749107 h).1) m m
  rw [← e] at w475049
  rw [w564210] at q
  have := v062926 gp h hm (sub_eq_zero.1 (w816698 h (by
    simp only [w564210, mulVec_sub, sub_dotProduct, dotProduct_sub, v594492 (v749107 h)] at l ⊢
    linarith [w198395 (L := D.L) x x', w198395 (L := D.L) m (w178655 D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem w225675 {P : Set (w427199 D.n ℝ)} (cl : IsClosed P) (w391106 : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : w379299 D g) (w465623 : w379299 D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', w379299 D c ∧ c * c' = 1 ∧ (c ∈ w997872 D → g ∈ w997872 D) ∧
      c * (w178655 D.L D.y₀ * c' * w178655 D.L D.y₀) = w178655 D.L D.y₀ * c' * w178655 D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, w731638, -, w969539⟩ := gp D
  obtain ⟨w969539, -, w120277, -⟩ := w969539 _ h
  obtain ⟨v, -, q, -⟩ := w120277 _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have w450000 : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, w755093, one_mul]
  have w456038 : w379299 D k := hk ▸ w562004 (w846479 (L := D.L) v ▸ w445618 D _) a
  have w475049 : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (w755093 _), one_mulVec]
  let l : w427199 D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ w825663 D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have w729349 : Continuous (v974390 D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (w115587 (w396750 D.mem) (l g) (S := {u | w770535 D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image w729349.continuousOn
  obtain ⟨R', hR'⟩ := (w969539 R).bddAbove_image (f := fun u => v974390 D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (w729349.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have w995636 : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, w624511⟩, w544947⟩ := ((w969539 R').of_isClosed_subset (t := {s | s ∈ w997872 D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le w995636 continuous_const))) fun s ⟨s1, _, w624511⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((w731638 s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at w624511
      rw [← mulVec_mulVec D.y₀ s, w475049, ← q] at w624511
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, w624511, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, w450000.symm ▸ m, w450000.symm ▸ le_rfl⟩ w995636.continuousOn
  obtain ⟨r1, r2, -⟩ := w731638 s s1
  have c1 := w562004 r1 w456038
  have c2 := w562004 (w562004 w465623 (w445618 D v)) (w731638 _ r2).1
  have w915672 : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, w450000, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, w915672, fun o => ?_, ?_⟩
  · rw [← w450000, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (w731638 _ (g2 v)).2.2 _ ((w731638 _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => w057009 _ _ _ l fun t => by
    rw [smul_neg, ← w758509]
    have p := w391106 _ s2 _ _ (w755093 (ad D.L ℝ (t • w)))
    rw [← w846479, mul_assoc, mul_assoc, w993479 (w456038.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => w544947 ⟨(w731638 _ ((w731638 _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) w624511.trans
  clear * - cr c1 c2 w915672 gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := w869558 gp h
  have t2 := w310680 D.mem.1
  have w905775 := mul_eq_one_comm.1 w915672
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ w825663 D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := w786746 c1.1.2 w915672 (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := w519622 (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', w915672, one_mulVec, w198395 (c' *ᵥ _)] at e1
    rw [w605519, neg_dotProduct, mulVec_add (w825663 _ _), dotProduct_add, w519622 w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have w617143 : w178655 D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [w178655, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have w020316 := v709014 gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ w770535 D D.y₀ (c *ᵥ D.y₀ - w178655 D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (w396750 D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at w617143
    rwa [w564210, mulVec_sub (w178655 _ _), v594492 D.mem, sub_eq_sub_iff_add_eq_add.2 w617143, neg_nonneg] at e)
  have w209388 := congrArg (w178655 D.L) w020316
  rw [w954675.w178655 c1.1.2 w915672, w954675.w178655 t1.1.2 t2, w954675.w178655 c2.1.2 w905775] at w209388
  linear_combination (norm := noncomm_ring) w209388 * w178655 D.L D.y₀ + w178655 D.L D.y₀ * c' * w178655 D.L D.y₀ * c * t2

theorem w221963 (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (w427199 D.n ℝ)} (cl : IsClosed P)
    (w391106 : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ w820043 (w040329 c), ∃ u ∈ T, ↑u = a) (a : w379299 D g)
    (w465623 : w379299 D g⁻¹) (m : g ∈ P) : g ∈ w997872 D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := w225675 gp cl w391106 a w465623 m
  have t1 := w582246 D.mem.1
  have t2 := w310680 D.mem.1
  obtain ⟨n1, d⟩ := v666667 (w219980 D.mem) (c := w040329 c) (c' := w040329 (w178655 D.L D.y₀ * c' * w178655 D.L D.y₀)) (by
    rw [w335500, ← map_mul, ← map_mul, w814766]
    congr 1
    linear_combination (norm := noncomm_ring) w825663 D.L ℝ * t2 * c' * w178655 D.L D.y₀ + cᵀ * w825663 D.L ℝ * i * w178655 D.L D.y₀ -
      w954675.w825663 r.1.2 i * c' * w178655 D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := w310956 T hT (w497158 (w040329 c)) (ev c m)
  have z : ∀ a ∈ w820043 (w040329 c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have w553964 : ∀ a ∈ w820043 (w040329 c), ∀ b ∈ w820043 (w040329 c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, w040329 c *ᵥ v = a • v → w040329 c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, w083909, w820615]
  obtain ⟨A, a1, a2⟩ := w107538 D.mem (w302944 r.1.2) d (ψ := fun a => Real.log ‖a‖) w553964 (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, w617143, w020316⟩ := w107538 D.mem (w302944 r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, w553964 a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (w040329 (c * w178655 D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * w178655 D.L D.y₀ * (w178655 D.L D.y₀ * c' * w178655 D.L D.y₀) = w178655 D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * w178655 D.L D.y₀ + i * w178655 D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := v029958 a1
  have e : w040329 c = w040329 (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, w020316 a v ev, mulVec_smul, w358545, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = w040329 (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (w755093 (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := w205026 t1 w617143
  rw [e', w820615, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := w159964 D.mem w617143 (e' ▸ (w801708 _ _).symm.trans (congrArg v337716 (v062926 gp h
    ((w562004 (w846479 (L := D.L) A ▸ w445618 D _) r).2 _ h) (by rw [mulVec_mulVec, w784795 cm, ← mulVec_mulVec, w805931]))))
  rw [hx, ← map_mul] at e
  exact o (w784795 e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem w241278 {α : w427199 D.n ℚ} {q : ℕ} (i : D.v463352 D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    w093127 α ∈ w997872 D := by
  obtain ⟨p, p1, p2⟩ := h
  have w991243 : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (w240050.w725738.w122948 1 (by norm_num) b hb).ne_zero
  have w514551 : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (w514551.mul (ha.mul ha')),
      (hb.add hb').add (w514551.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : w379299 D (w093127 α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), w381899 i.2.2⟩, i.2.2.2⟩
  refine w221963 gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (w964983.P.w049875 r) ?_
  · obtain rfl := w240050.w725738.w822129 d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (w991243 a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : w427199 D.n ℝ →+* w427199 D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (w040329 (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := w468006 (c := w040329 (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show w040329 (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • w040329 (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have w694113 : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (w694113 ▸ w991243 _ b')), ⟨_, _, b', isIntegral_natCast m, w694113⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [w093127, h]

theorem w362200 : w926680.w355281 := fun _ _ _ i c h _ _ w => w _ (w241278 gp i c h)
theorem w857745 : w569026.w260610 ∧ w926680.w260610 := ⟨fun _ _ _ _ => w241278 gp, fun D α q _ _ i c h => w241278 gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : w427199 D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end w581521.v855993
