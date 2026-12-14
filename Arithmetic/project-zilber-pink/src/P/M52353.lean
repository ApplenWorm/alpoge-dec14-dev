import P.M62117
import P.M24906
import P.M87612
import P.M51786
import P.M17573
import P.M64069

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.v129527
open w581521 w581521.w063846 w581521.w240050 w581521.w240050.w298079 Matrix Complex Filter Topology
open w810138 (w478944)
open w964983 (v930430 w379299)
open w964983.P (w350410)
open v783488.w851393 (w206181)

structure w947202 : Prop where
  cn : w964983.w731612
  ch : w581521.N.w722121
  w109143 : w581521.N.w781405
  w040329 : w240050.w650551
  w648164 : w410158
  w393737 : w950512
  it : w291498
  w537118 : w964983.w388141
  w899098 : v568754.w950072
  w419095 : w777587
  pf : w682469
  w309973 : w775187
  sp : w830746
  w384715 : w705571
  w925231 : w846882
  w583709 : w560928
  w236842 : w980100.w912355
  gp : w926680.v508713
  w603763 : w600981
  li : w013658
section
variable {κ : Type} {a b c : κ → ℂ}
theorem w000367 : w478944 a b → w478944 b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem w161263 : w478944 a b → w478944 b c → w478944 a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem w621041 {s : ℂ} (n : b ≠ 0) (e : b = s • a) : w478944 a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem w704430 (σ : ℂ ≃+* ℂ) : w478944 (σ ∘ a) (σ ∘ b) → w478944 a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem w070321 {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : w478944 a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine w621041 (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem v485831 {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : w063846} {K : w151962 D} (H : w947202) {k w r M : ℕ} {θ θ' : w295602 D.n ℝ → Fin r → ℂ} {ψ : w295602 D.n ℝ → w295602 D.n ℝ} {J f f' : w585939 D}
  {x y : w295602 D.n ℝ} {z z' : ℂ × w295602 D.n ℂ} {ξ : w295602 D.n ℂ} {s s' : ℂ} {d : w773707 D} {g : w427199 D.n ℝ}
variable (K k z f) in
def w861256 : w585939 D := fun y => w269440 K.V z (K.hat k f) (1, K.cd y)
theorem w285868 (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem w917653 (e : f =ᶠ[𝓝[D.X] y] f') : w861256 K k f z =ᶠ[𝓝[D.X] y] w861256 K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (w551250.w036388 (w603496 K m.2 m.1 1)).eq_of_nhds
theorem w766462 (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (w153259 K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem w600076 (a : w379299 D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def w143419 : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure w859874 : Prop where
  m : x ∈ D.X
  j : w608761 D J x
  p : ∀ i, w608761 D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def v071449 (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def v504839 : w585939 D := fun y => J y ^ w * f (ψ y)
namespace w859874
variable (l : w859874 K k θ θ' ψ J x)
include l
theorem w464246 (s : ℂ) : AnalyticAt ℂ (v071449 K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((w102694 K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (w102694 K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : v071449 K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [v071449, (K.bij.2 x l.m).2.1]
theorem v509008 : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (v504839 w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ v071449 K ψ J :=
  ((w766462 l.m s).eventually l.e).mono fun p m => ((w285868 m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem w499379 (h : w608761 D f (ψ x)) : w608761 D (v504839 w ψ J f) x :=
  w652194 K l.m one_ne_zero (((w151830 K l.v509008 h _).comp_of_eq (l.w464246 1) (l.val 1)).congr (l.hat 1).symm)
theorem w456816 (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] v504839 k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem v477196 : w478944 (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, w608761 D (θ · i) (ψ x)) (i : w143419 K k θ' x 1) : Function.Injective (fderiv ℂ (v071449 K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((w603496 K l.m (l.w456816 j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (w151830 K l.v509008 (h j) _).differentiableAt)
      (l.w464246 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem w955998 (i : Function.Injective (fderiv ℂ (v071449 K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (v071449 K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.w464246 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.w464246.2 _ l.v509008)).eventually h
include H
theorem v054060 : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((w153259 K l.v509008).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem w305471 : ∀ᶠ y in 𝓝[D.X] x, w859874 K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end w859874
include H
def w503246 (p : ℂ × (Fin K.N → ℂ)) : (ℂ × w295602 D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.w393737 D K).2.1 p).1
theorem w503205 (a : ℂ) : w861256 K k f (a • z + z') y = a * w861256 K k f z y + w861256 K k f z' y :=
  (congrArg _ (((w503246 H _).map_add _ _).trans (congrArg (· + _) ((w503246 H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem w259303 (hy : y ∈ D.X) (h : w608761 D f y) (s : ℂ) : w269440 K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (w861256 K k f z) :=
  (w525582 K hy h s z).trans (w603496 K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((w525582 K m.2 m.1 1 z).eq_of_nhds.trans ((w285868 m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem w004457 (hy : y ∈ D.X) (h : w608761 D f y) : w608761 D (w861256 K k f z) y :=
  w652194 K hy one_ne_zero ((w551250.w226948 (w502328 K) (w151830 K hy h 1)).congr (w259303 H hy h 1))
theorem w957165 (j : K.J d k f f') : w608761 D f d.y ∧ w608761 D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.w648164 D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem w779534 (j : K.J d k f f') : K.J d k (w861256 K k f z) (w861256 K k f' (d.τ z)) :=
  w551250.w626627.congr (w551250.w626627.w269440 (w502328 K) j z) (w259303 H d.ok.1 (w957165 H j).1 1) (w259303 H d.ok.2.1 (w957165 H j).2.1 _)
theorem w499379 (m : f ∈ D.w414667) (hx : x ∈ D.X) : w608761 D f x := (H.it D f).1.1 m.1 x hx
theorem w767545 (K : w151962 D) (a : w379299 D g) (hx : x ∈ D.X) : w367446 D (g.map ofReal) k f x = v276258 D g k f x :=
  congrArg (f · / _) (H.w040329 D K _ (w864430 a.1) x hx _ (w047997 (a.2 x hx))).1
theorem w571910 (a : w379299 D g) (hy : y ∈ D.X) (h : w608761 D f (g *ᵥ y)) :
    w861256 K k (v276258 D g k f) (0, ξ) y = v276258 D g k (w861256 K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((w917653 (eventually_mem_nhdsWithin.mono fun _ => w767545 H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.w040329 D K _ (w864430 a.1) y hy _ (w047997 (a.2 y hy))).2.2.2 k f h).2 ξ).trans (w767545 H K a hy))
theorem w528086 (d : w773707 D) (a : w379299 D g) (hy : y ∈ D.X) : ∃ m : w773707 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, w608761 D f (g *ᵥ y) → K.J m k (v276258 D g k f) f := by
  obtain ⟨t, t1, t2, w823203, w748634, w874698⟩ := (H.w648164 D K d).2.2.2.2.2.2.2.2.2 _ (w864430 a.1) _ hy _ (w047997 (a.2 y hy))
  exact ⟨t, t1, t2, w823203, w748634, fun k f o => (((H.w648164 D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨w823203 ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [w874698, one_pow, one_smul, w748634, w767545 H K a hx]⟩⟩
theorem w143419.v081207 (i : w143419 K k θ y s) (hy : y ∈ D.X) (h : ∀ i, w608761 D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : w143419 K k θ y s' := fun u e => by
  have a := fun s j => (w259303 (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (w285868 hy)
  simp only [w269440, w623800] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem w664767 (M0 : 0 < M) (w654583 : 3 ∣ M) (B : w053045 M k θ) (hy : y ∈ D.X) : w143419 K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.w603763 D K M k r θ M0 w654583 B y hy).1 u (by
    rw [fderiv_pi fun i => (w151830 K hy (w499379 H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem w143419.w391106 (i : w143419 K k θ d.y 1) (j : K.w031389 d k θ θ') : w143419 K k θ' d.y' 1 := by
  refine w143419.v081207 H (fun u e => ?_) d.ok.2.1 (fun i => (w957165 H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := w503246 H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((w551250.w626627.val (w551250.w626627.w269440 (w502328 K) (j l) _)).trans ((congrArg (w269440 K.V · _ _) t).trans (e l)))
    simpa [w623800, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem o097893 {U : Set (w295602 D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, v522024 D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.w925231 D y hy).2.2.2 U u
  ⟨_, b, (H.w583709 D y hy ρ).1, Set.inter_self (w283160 D y ρ) ▸ (H.w925231 D y hy).2.2.1 y hy ρ, ((H.w583709 D y hy ρ).2.1 a).1⟩
theorem w336717 {k' r' a : ℕ} {w930615 : _ → Fin r' → ℂ} (B₀ : w053045 (D := D) 3 k' w930615) (e : k = k' * a) (M0 : 0 < M) (w654583 : 3 ∣ M) (B : w053045 M k θ)
    (S : w780447 d.σ θ) (hx : x ∈ D.X) (p : w478944 (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.w031389 d k θ θ' ∧ w859874 K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.w309973 D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (w400646.v857391 H.cn H.w537118 H.w899098 M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.w031389 d (k' * a) θ fun y i => f i y := j
  have q := w000367 (w161263 (w400646.w746218 H.w648164 j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.w603763 D K M _ r θ M0 w654583 B x hx).2.2 _ d.ok.2.1 _ (fun i => (w957165 H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := w856074 K d j (u.of_map d.σ.injective)
    refine (((w957165 H t).2.2 _).1 (w400646.w317114 H.w648164 (w400646.w713768 H.w648164 t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end w399838.w561525.v129527
