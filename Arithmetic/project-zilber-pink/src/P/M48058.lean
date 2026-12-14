import P.M23711
import P.M91580
import P.M42012
import P.M95504
import P.M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.w674619
open Matrix Set w581521.L w581521.w397618 w581521.w397618.w534253
variable {D : w063846} {T : w534253} (o : w057085 T D) {y : w295602 D.n ℝ} {f : T.R} {j : ℕ}

theorem w221738 (y : w295602 D.n ℝ) : w933418.v159054 (1 : w427199 D.n ℚ) y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
theorem w810144 (h : T.v593690 j f) : D.w750543 fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.w955998 f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.w357546 M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem v201174 (h : T.v593690 j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem w719578 (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem w339465 (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem w200352 (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (w719578 o x)).1
theorem w246104 (m : T.w558391) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.w729444 x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : w295602 D.n R}
variable (D) in
def w142759 (x : w295602 D.n R) : w427199 D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def w131897 (R : Type) [Field R] : Set (w295602 D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem w761556 (h : x ∈ w131897 D R) : -x ∈ w131897 D R := by
  rwa [w131897, mem_setOf, w846479, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem w532308 (h : x ∈ w131897 D R) {w : w427199 D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem w758355 (h : x ∈ w131897 D R) : w142759 D x * w142759 D (-x) = 1 := by
  rw [w142759, w142759, w846479, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem w215262 {𝔱} (ρ : w816339 D 𝔱) (φ : R →+* ℂ) (h : x ∈ w131897 D R) : L.w954675 D.L (w142759 D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, w142759 D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [w142759, (w532308 h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := w509195.w463762 (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [w747705.w608453] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, w512220, w550753, mulVec_add, mulVec_sub, z, v511422 (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, w142759, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem w218881 {x : w295602 D.n ℚ} (h : w729349 x ∈ w131897 D ℝ) : x ∈ w131897 D ℚ ∧ w343542 (w142759 D x) = w142759 D (w729349 x) := by
  have a : 1 - ad D.L ℝ (w729349 x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, w691207]; rfl
  have b : 1 + ad D.L ℝ (w729349 x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, w691207]; rfl
  have c : x ∈ w131897 D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [w142759, w142759, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem w370994 : Continuous (ad D.L ℝ) := (w747705.w447472 D.L ℝ).continuous_of_finiteDimensional
theorem w588076 (y : w295602 D.n ℝ) : ContinuousOn (fun x => w142759 D x *ᵥ y) (w131897 D ℝ) := by
  simp only [w142759, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub w370994).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub w370994).matrix_adjugate.matrix_mul (continuous_const.add w370994)).matrix_mulVec
      continuous_const).continuousOn
theorem w812288 : (0 : w295602 D.n ℝ) ∈ connectedComponentIn (w131897 D ℝ) 0 := mem_connectedComponentIn (by simp [w131897, w611040])
theorem w829456 {𝔱} (ρ : w816339 D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (w131897 D ℝ) 0) : w142759 D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (w131897 D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((w588076 y).mono s)).subset_connectedComponentIn
    (F := w715738 D.L) ⟨0, w812288, by simp [w142759, w611040]⟩ (image_subset_iff.2 fun x b => w954675.w715738 (w215262 ρ Complex.ofRealHom (s b)) (w758355 (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem w905919 {x} (a : x ∈ connectedComponentIn (w131897 D ℝ) 0) : -x ∈ connectedComponentIn (w131897 D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := w131897 D ℝ)
    ⟨0, w812288, neg_zero⟩ (image_subset_iff.2 fun _ b => w761556 (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem w767790 {𝔱} (ρ : w816339 D 𝔱) {x} (a : w729349 x ∈ connectedComponentIn (w131897 D ℝ) 0) : ∃ d, w933418.w940399 D D d (w142759 D x) := by
  have s := connectedComponentIn_subset (w131897 D ℝ) 0
  have h : ∀ x, w729349 x ∈ connectedComponentIn (w131897 D ℝ) 0 → D.Hom D (w142759 D x) := fun x a =>
    ⟨w215262 ρ (Rat.castHom ℂ) (w218881 (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (w218881 (s a)).2).mpr (w829456 ρ b a)⟩
  have i := w758355 (w218881 (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (w142759 D x q.1 q.2).den * (w142759 D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (w905919 a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (w142759 D x q.1 q.2).den * (w142759 D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem w018580 (a2 : w810138.F.w410957) (hc : Lie.w725101) (w059456 : F.w406020) (w858088 : F.w600746) (ho : v568754.w444342) : w978167 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 w654583 is => by
  have w253539 := b.1.1
  have mt : D.v804134 D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.w644741
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [w221738, (o.sc _ w253539).1] at v
  obtain ⟨k, w450000 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 w654583).1.model.ne _ w253539)
  have p := (w339465 o (Units.mk0 _ (mul_ne_zero (w246104 m v) (pow_ne_zero (a + 1) w450000)))⁻¹ _).trans (o.sc _ w253539).1
  refine ⟨_, p, fun i => ?_, fun d f w309973 h => by_contra fun w085608 => ?_⟩
  · refine (congrArg (· ∈ w340002) ?_).mp (prod_mem (t := Finset.univ) fun j _ => w234091.v747052.w183156 a2 w059456 w858088 C M0 w654583
      ⟨w253539, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := w246104 m v
    rw [v201174 (m.w617143 i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have w582664 := connectedComponentIn_subset (w131897 D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (w142759 D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (w131897 D ℝ) 0 ∩ range w729349) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (w767790 ρ u)
    have c : Commute (ad D.L ℚ w) (w933418.w277309 ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.w481399.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (w532308 (w218881 (w582664 u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := w200352 o (g • x)
    rw [t, v201174 w309973, o.eqv, p, q, show w933418.v159054 (w142759 D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (w218881 (w582664 u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (w810144 o w309973)).1).comp ((w588076 _).mono w582664) fun u => w829456 ρ w253539) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range w729349) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := w131897 D ℝ)
      (isOpen_ne_fun ((continuous_const.sub w370994).matrix_det.mul (continuous_const.add w370994).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton w085608)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := w200352 o x
  obtain ⟨u, u1, w780697⟩ := h1.surjOn (w719578 o x)
  show T.ev x f = 0
  rw [t, v201174 w309973, ← w780697]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [w611040, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end w581521.v169275.w674619
