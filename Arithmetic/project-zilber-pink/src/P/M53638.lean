import P.M23711
import P.M92253
import P.M11062
import P.M35830
import P.M42012

set_option autoImplicit false
noncomputable section
namespace w581521.v169275.w442963
open Matrix Filter Topology w581521.L w581521.w397618
open NormedSpace (exp)
open w964983 (w379299)

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸))
include cl
theorem v539520 {c : ℝ → 𝔸} {X : 𝔸} (d : HasDerivAt c X 0) (e : c 0 = exp 0) (m : ∀ᶠ t in 𝓝 0, c t ∈ C) : exp X ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  have t := (tendsto_nat_floor_div_atTop.comp tendsto_inv_nhdsGT_zero).smul k
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [(m.and ((e ▸ d.continuousAt.tendsto).eventually h.eventually_right_inverse)).filter_mono nhdsWithin_le_nhds,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, a.2]
  exact pow_mem a.1 _
theorem w097599 {A : 𝔸} (m : ∀ᶠ t : ℝ in 𝓝 0, Ring.inverse (1 - t • A) * (1 + t • A) ∈ C) : exp (A + A) ∈ C := by
  have a := (hasDerivAt_id (0 : ℝ)).smul_const A
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)).comp_hasDerivAt_of_eq 0 (a.const_sub 1) (by simp)
  exact v539520 cl (by simpa using b.fun_mul (a.const_add 1)) (by simp) m
end

section
variable {n : ℕ} {L : w148367 n} {R S : Type} [CommRing R] [CommRing S] {A : w427199 n R}
def w093081 (A : w427199 n R) : w427199 n R := (1 - A)⁻¹ * (1 + A)
variable (L R) in
def w213784 : Prop := ∀ x u v, ad L R x *ᵥ ad L R (ad L R x *ᵥ u) *ᵥ ad L R x *ᵥ v = 0
theorem v620471 (τ : R →+* S) (v : w295602 n R) : ad L S (τ ∘ v) = (ad L R v).map τ := by ext; simp [ad, Matrix.sum_apply]
theorem w213784.w807418 (h : w213784 L S) (τ : R →+* S) (i : Function.Injective τ) : w213784 L R := fun x u v => funext fun k => i (by
  have m : ∀ a b : w295602 n R, ad L S (τ ∘ a) *ᵥ (τ ∘ b) = τ ∘ (ad L R a *ᵥ b) := fun a b => funext fun k => by
    rw [v620471]; exact (τ.map_mulVec _ _ k).symm
  have := congrFun (h (τ ∘ x) (τ ∘ u) (τ ∘ v)) k
  simp only [m] at this
  exact this.trans (map_zero τ).symm)
theorem w377733 (u : IsUnit (1 - A).det) : (1 - A) * w093081 A = 1 + A := mul_nonsing_inv_cancel_left _ _ u
theorem w452666 (u : IsUnit (1 - A).det) {B C : w427199 n R} (h : (1 - A) * B = (1 - A) * C) : B = C :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel h
theorem w758355 (u : IsUnit (1 - A).det) (u' : IsUnit (1 - -A).det) : w093081 A * w093081 (-A) = 1 := w452666 u (by
  rw [← mul_assoc, w377733 u, ← sub_neg_eq_add, w377733 u', mul_one, sub_eq_add_neg])
theorem w532308 (u : IsUnit (1 - A).det) {B : w427199 n R} (h : B * A = A * B) : w093081 A * B = B * w093081 A := w452666 u (by
  rw [← mul_assoc, w377733 u, ← mul_assoc, show (1 - A) * B = B * (1 - A) by rw [sub_mul, mul_sub, h, one_mul, mul_one],
    mul_assoc, w377733 u, add_mul, mul_add, h, one_mul, mul_one])
theorem w242194 (τ : R →+* S) : (1 - A.map τ).det = τ (1 - A).det := by rw [τ.map_det, map_sub, map_one]; rfl
theorem w989813 (u : IsUnit (1 - A).det) (τ : R →+* S) : (w093081 A).map τ = w093081 (A.map τ) := by
  have u' : IsUnit (1 - A.map τ).det := w242194 τ ▸ u.map τ
  have := congrArg τ.mapMatrix (w377733 u)
  rw [map_mul, map_sub, map_add, map_one] at this
  exact w452666 u' (this.trans (w377733 u').symm)
theorem w215262 (h : w213784 L R) {x : w295602 n R} (u : IsUnit (1 - ad L R x).det) : w581521.L.w954675 L (w093081 (ad L R x)) := fun a => by
  have s : ∀ a, ∃ b, a = (1 - ad L R x) *ᵥ b := fun a => ⟨(1 - ad L R x)⁻¹ *ᵥ a, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  have r : w093081 (ad L R x) * (1 - ad L R x) = 1 + ad L R x := (w532308 u (by noncomm_ring)).trans (w377733 u)
  refine w452666 u (ext_iff_mulVec.2 fun b => ?_)
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨b, rfl⟩ := s b
  rw [← mul_assoc, w377733 u, mulVec_mulVec a, r, ← mul_assoc, mulVec_mulVec b (_ * _ * _), mul_assoc (_ * _), r]
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, w512220, w550753, mulVec_add, mulVec_sub, h x a b]
  rw [v511422 x a b]
  abel
end

theorem w588076 {n : ℕ} {A : w427199 n ℝ} (u : IsUnit (1 - A).det) : ContinuousAt w093081 A :=
  ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt u.unit)).comp (f := fun A => 1 - A) (by fun_prop)).mul (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem w834365 {n : ℕ} {C : Submonoid (w427199 n ℝ)} (cl : IsClosed (C : Set (w427199 n ℝ))) {A : w427199 n ℝ}
    (m : ∀ᶠ t : ℝ in 𝓝 0, w093081 (t • A) ∈ C) : exp (A + A) ∈ C := w097599 cl (by simpa only [w093081, nonsing_inv_eq_ringInverse] using m)

theorem v279909 (gp : w926680.v508713) {D : w063846} (h : w213784 D.L ℂ) (S : Submonoid (w427199 D.n ℝ)) (hS : ∀ x d, IsUnit (1 - ad D.L ℚ x).det →
    w933418.w940399 D D d (w093081 (ad D.L ℚ x)) → (w093081 (ad D.L ℚ x)).map (Rat.castHom ℝ) ∈ S) (v : w295602 D.n ℝ) :
    exp (ad D.L ℝ v) ∈ closure (S : Set (w427199 D.n ℝ)) := by
  have hr := h.w807418 Complex.ofRealHom Complex.ofReal_injective
  have hq := hr.w807418 (Rat.castHom ℝ) Rat.cast_injective
  have c : Continuous (ad D.L ℝ) := (w447472 D.L ℝ).continuous_of_finiteDimensional
  have w571971 : ∀ {p : w295602 D.n ℝ → Prop}, (∀ᶠ x in 𝓝 0, p x) → ∀ᶠ x in 𝓝 0, p x ∧ p (-x) := fun e =>
    e.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually e)
  have e1 : ∀ᶠ x in 𝓝 0, IsUnit (1 - ad D.L ℝ x).det :=
    (((continuous_const.sub c).matrix_det.continuousAt (x := 0)).eventually_ne (by simp [w611040])).mono fun _ => Ne.isUnit
  have e2 : ∀ᶠ x in 𝓝 0, w379299 D (w093081 (ad D.L ℝ x)) := by
    have t : Tendsto (fun x => w093081 (ad D.L ℝ x)) (𝓝 0) (𝓝[{g | N.v298013 D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [w611040, w093081, Function.comp_def] using ((w588076 e1.self_of_nhds).comp c.continuousAt).tendsto, (w571971 e1).mono fun x a =>
        ⟨isUnit_det_of_right_inverse (w758355 a.1 (w846479 (L := D.L) x ▸ a.2)), w215262 hr a.1⟩⟩
    exact (t.eventually ((gp D).2.2.2.1 _ univ_mem)).mono fun x ⟨w, _, e⟩ => e ▸ ((gp D).2.2.1 _ ((gp D).2.1 w)).1
  have w694113 : ∀ᶠ x in 𝓝 0, w093081 (ad D.L ℝ x) ∈ S.topologicalClosure := by
    refine (w571971 (e1.and e2)).eventually_nhds.mono fun x a => mem_closure_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.1 (DenseRange.piMap (fun _ => Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually a).mono ?_)
      ((w588076 a.self_of_nhds.1.1).comp c.continuousAt).tendsto
    rintro _ ⟨⟨q, rfl⟩, b⟩
    have k : ∀ q : w295602 D.n ℚ, IsUnit (1 - ad D.L ℝ (Rat.castHom ℝ ∘ q)).det ∧ w379299 D (w093081 (ad D.L ℝ (Rat.castHom ℝ ∘ q))) →
        IsUnit (1 - ad D.L ℚ q).det ∧ D.Hom D (w093081 (ad D.L ℚ q)) := fun q b => by
      rw [v620471, w242194, isUnit_map_iff] at b
      exact ⟨b.1, w215262 hq b.1, (w989813 b.1 (Rat.castHom ℝ) ▸ b.2.2 :)⟩
    obtain ⟨u, a1⟩ := k q b.1
    obtain ⟨u', a2⟩ := k (-q) (by rw [show Rat.castHom ℝ ∘ (-q) = -(Rat.castHom ℝ ∘ q) from funext fun _ => map_neg _ _]; exact b.2)
    rw [w846479] at u' a2
    obtain ⟨d, hd⟩ := w581521.w701186.w169814 a1 a2 (mul_eq_one_comm.1 (w758355 u u')) (w758355 u u')
    have := hS q d u hd
    rwa [w989813 u, ← v620471] at this
  have := w834365 S.isClosed_topologicalClosure (A := ad D.L ℝ ((2 : ℝ)⁻¹ • v)) (by
    simp only [← w758509]
    exact ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ ((2 : ℝ)⁻¹ • v))).eventually w694113)
  rwa [← w512220, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero] at this

theorem w018580 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (ch : N.w722121) (gp : w926680.v508713) (w072722 : w243304.w909851) : w978167 :=
    fun D 𝔱 ρ C M T o m one M0 w654583 is => by
  have w253539 : D.y₀ ∈ D.X := one.1.1.1
  obtain ⟨x, hx, rat⟩ : ∃ x, o.pr x = D.y₀ ∧ m.v542217 w340002 x := by
    obtain ⟨a, e, h, -⟩ := is.w644741
    obtain ⟨s, hs⟩ := h (o.sec D.y₀)
    rw [(o.sc _ w253539).1, show w933418.v159054 (D := D) (D' := D) 1 D.y₀ = D.y₀ by simp [w933418.v159054]] at hs
    by_cases z : ∀ i, T.ev (o.sec D.y₀) (m.z i) = 0
    · exact ⟨_, (o.sc _ w253539).1, fun i => z i ▸ zero_mem _⟩
    obtain ⟨i₀, z⟩ := not_forall.1 z
    refine ⟨(Units.mk0 _ z)⁻¹ • o.sec D.y₀, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc _ w253539).1, fun i => ?_⟩
    rw [show T.ev _ (m.z i) = _ * T.ev _ (m.z i) from m.w617143 i _ _, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div, hs i, hs i₀,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hs i₀ ▸ z)), ← Finset.prod_div_distrib]
    exact prod_mem fun j _ => w234091.v747052.w183156 w109143 w059456 w858088 C M0 w654583 (w072722 D _ 𝔱 one.1).1 _ _
  refine ⟨x, hx, rat, fun d f hf h => ?_⟩
  have w322294 : ∀ x, o.pr x ∈ D.X := fun x => o.im.1.le ⟨x, rfl⟩
  have w617143 : ∀ x, T.ev x f = 0 ↔ T.ev (o.sec (o.pr x)) f = 0 := fun x => by
    obtain ⟨s, e⟩ := (o.im.2 _ x).1 (o.sc _ (w322294 x)).1
    nth_rewrite 1 [e]
    rw [show T.ev (s • _) f = _ * T.ev _ f from hf s _, mul_eq_zero_iff_left (pow_ne_zero d s.ne_zero)]
  have cont : ContinuousOn (fun y => T.ev (o.sec y) f) D.X := by
    obtain ⟨A, a, b⟩ := T.w955998 f
    obtain ⟨N, p, q⟩ := (o.op A).1 a
    obtain ⟨φ, c, e⟩ := ((o.w357546 N d (fun y => T.ev (o.sec y) f) p).2 ⟨1, fun _ => 1, fun _ => f, fun _ => ⟨hf, fun g γ r e => b g (q g γ r e)⟩,
      fun y _ => by simp⟩).1.1
    exact (c.continuousOn.comp ((ch D).1 _ w253539).1 (Set.mapsTo_image _ _)).congr e
  let S := ((Submonoid.centralizer {w933418.w277309 ρ.ω}).comap o.mat).map ((Rat.castHom ℝ).mapMatrix.toMonoidHom.comp o.mat)
  by_contra w085608
  refine (T.ind {f} ((linearIndepOn_singleton_iff w340002).2 w085608)).ne_zero rfl (funext fun x' => (w617143 x').2 ?_)
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ w253539).2.2.1 _ (w322294 x')
  have a := v279909 gp (w509195.w463762 ρ.wt) S (fun q d u k => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨d, k⟩
    refine ⟨g, ?_, congrArg (·.map (Rat.castHom ℝ)) hg⟩
    rintro _ rfl
    rw [hg]
    refine (w532308 u ?_).symm
    simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.w481399.2.1 (Pi.single i 1))
    rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by
      simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl] at this
    exact this) v
  have b : o.pr x' ∈ closure {y ∈ D.X | T.ev (o.sec y) f = 0} := e ▸ map_mem_closure (f := (· *ᵥ D.y₀))
    (continuous_id.matrix_mulVec continuous_const) a (by
      rintro _ ⟨g, k, rfl⟩
      have e : o.pr (g • x) = _ := hx ▸ o.eqv g x
      exact (e ▸ ⟨w322294 _, (w617143 _).1 (h g (k _ rfl).symm)⟩ : w933418.v159054 (o.mat g) D.y₀ ∈ {y ∈ D.X | T.ev (o.sec y) f = 0}))
  exact ((cont _ (w322294 x')).mono fun _ h => h.1).eq_const_of_mem_closure b fun _ h => h.2

end w581521.v169275.w442963
