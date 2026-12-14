import P.M71851

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.v129527
open w581521 w581521.w063846 w581521.w240050 w581521.w240050.w298079 Matrix Complex Filter Topology
open w810138 (w478944)
open w964983 (v930430 w379299)
open w964983.P (w350410)
open v783488.w851393 (w206181)

section
variable {D : w063846} {K : w151962 D} (H : w947202) {k w r M : ℕ} {θ θ' θ₂ : w295602 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : w295602 D.n ℝ → w295602 D.n ℝ} {J J₂ f f' : w585939 D}
  {x y : w295602 D.n ℝ} {z z' : ℂ × w295602 D.n ℂ} {ξ : w295602 D.n ℂ} {d d₂ : w773707 D} {g e : w427199 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : w473129 D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem w554478 (w464246 : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, w269440 V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (w464246.eventually_analyticAt.and (w464246.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem w662977 (w464246 : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    w269440 V a (F ∘ Ψ) =ᶠ[𝓝 q] w269440 V b F ∘ Ψ := ((w554478 w464246 h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem w341554 (d : w773707 D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ w350410).2 y hy
  obtain ⟨a, a1, a2, rfl, w560602, -⟩ := (H.w648164 D K d).2.2.2.2.2.2.2.2.2 _ ((H.w109143 D).1 _ (v509967 H.w109143 t)) _ w350410 _ t'
  have := ((H.w648164 D K a).2.2.1 _).1.1 (a2 ▸ (w854309 K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [w773707.τ, a1, w560602, (K.bij.2 _ hy).2.2, show ∀ v : w295602 D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (v783488.w851393.w116488 D.mem (t ▸ v783488.w851393.w736555 D.mem _)), one_mulVec] at this
theorem w503544 (d : w773707 D) (w140793 : w705121 D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := w620167.w001567 w140793 hy (neg_ne_zero.2 I_ne_zero) (w620167.w476498 (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := w341554 H d m.2 (congrArg Prod.snd m.1)
      rw [v783488.w851393.w243478, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (w503246 H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (w623800 K _ _ _) (w105420 w140793 a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem w565985 (d : w773707 D) (w140793 : w705121 D e) (B : w053045 3 k θ) (l : w859874 K k θ θ' ψ J x) (i : w143419 K k θ' x 1) (h : ∀ ξ, ∃ z, w299855 K k θ θ' ψ J x z ξ) :
    ∃ c : w773707 D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, w608761 D f (ψ x) → K.J c w (v504839 w ψ J f) f := by
  have w464246 := l.w464246 1
  have ho := v180293 H B l.v509008
  have ha := fun i => l.val 1 ▸ w151830 K (k := k) l.v509008 (ho i) (1 * J x)
  have w842588 := l.inj ho i
  let R : Submodule ℂ ((ℂ × w295602 D.n ℂ) × ℂ × w295602 D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (v071449 K ψ J) p (w503246 H p a.1) = w503246 H (v071449 K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have w575353 : ∀ z z', (∀ i, w269440 K.V z (K.hat k (θ · i) ∘ v071449 K ψ J) =ᶠ[𝓝 (1, K.cd x)] w269440 K.V z' (K.hat k (θ · i)) ∘ v071449 K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => w554478 (V := K.V) (a := z) w464246 (ha i), (w766462 l.m 1).eventually (l.w305471 H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((w664767 H three_pos dvd_rfl B c.v509008).v081207 H c.v509008 (v180293 H B c.v509008) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, w861256 K k (θ' · i) z =ᶠ[𝓝[D.X] x] v504839 k ψ J (w861256 K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => w575353 _ _ fun i =>
    ((w551250.w036388 (l.hat 1).symm).trans (w259303 H l.m (l.w499379 (ho i)) 1)).trans ((w603496 K l.m ((w917653 (l.w456816 i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (w259303 H l.v509008 (ho i) _).symm :).comp_tendsto w464246.continuousAt)))
  have w012213 : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => w464246.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (w623800 K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, v071449, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have w059037 : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => w575353 _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (w551250.w036388 (V := K.V) (x := a.1) (w662977 (V := K.V) (a := b.1) (b := b.2) w464246 v (ha i))).trans
      (w662977 (b := a.2) w464246 u (w551250.w226948 (w502328 K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp w464246).eventually_analyticAt, w464246.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 w042049 w182631
    exact neg_injective ((((H.w393737 D K).2.2.1 _ _ _ _ w042049).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.w393737 D K).2.2.1 _ _ _ _ w182631))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (w105420 w140793 u p)).trans ((map_zero _).trans (w105420 w140793 v _).symm)
  have w456038 : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => w503544 H d w140793 l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.w464246.2 _ l.m)).eventually ((Eventually.and u (w464246.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds w842588))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have w475049 : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (w503544 H d w140793 l.v509008 l.n (l.w955998 w842588 (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (w012213 a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : w427199 D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (w221971 w140793 (S v).2) (mulVec_zero _))) (z0 _ 0 (w221971 w140793 v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := w620167.w879939 w140793
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, w221971 w140793, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (w221971 w140793 _)), add_sub_cancel_left]
  have w624511 : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.w550753, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, w221971 w140793, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have w886459 := fun a b => w456038 _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (w059037 _ (s1 a) _ (s1 b)))
  have hm : L.w954675 D.L u := fun a => mulVec_injective (funext fun b => by
    have := (w886459 a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, w624511, w624511, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => w323419 (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (w886459 a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [w475049 (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have w674330 := mul_nonsing_inv u un
  have w399631 := nonsing_inv_mul u un
  have hi := hm.v308409 w674330
  let c : w773707 D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.v509008, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((v757872 (L.w084195 D.mem) (w597808 x) (w597808 _) (g' := u) (by
      rw [← congrArg (· * u) (hi.w825663 w399631), mul_assoc, w399631, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => w551250.w626627.congr ((w551250.w081804 _ _ K.V (w502328 K) (.refl ℂ) c.τ _ _).2.2.2.2 _ w464246 (l.val 1) (fun a => ?_) _
      (w151830 K l.v509008 o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (w012213 a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, w674330, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.w628068 (w964983.P.v749107 l.v509008), sub_self]
  have q := (((H.w393737 D K).2.2.2.2 _ l.v509008).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := w341554 H d l.m ((congrArg Prod.snd (w842588 (((s1 _).self_of_nhds.trans q).trans (w012213 _).self_of_nhds.symm))).trans (by simp [w503246, w475575]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end w399838.w561525.v129527
