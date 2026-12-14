import P.M80741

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
include H
variable (B : w053045 3 k θ)
include B
theorem w956829 (w140793 : w705121 D e) (S : w780447 d.σ θ) (hx : x ∈ D.X) (h : ∀ v, v747052 K k θ x (D.pm x *ᵥ v) d.σ) (j : K.w031389 d k θ θ') (l : w859874 K k θ θ' ψ J d.y') :
    ∃ a, w588642 K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', w608761 D f' (ψ d.y') → K.J d w f (v504839 w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, w915672, w905775⟩ := w565985 H d w140793 B l ((w664767 H three_pos dvd_rfl B d.ok.1).w391106 H j) (all H B S w140793 hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, w560602⟩ := (H.w648164 D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => w560602 w f _ f' j (w905775 w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans w915672, fun i => this _ _ _ (v180293 H B l.v509008 i) (((w957165 H (j i)).2.2 _).2 (l.w456816 i))⟩, this⟩
theorem w623655 {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : w379299 D (w343542 α)) (p : w379299 D g) (b : w379299 D β) (w747348 : β *ᵥ D.y₀ = D.y₀) (s : w343542 α * g = g * β)
    (l1 : ∀ u a, w608761 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (w079641 : ∀ φ : _ → w295602 D.n ℝ, (∀ i, w608761 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : w295602 K.N ℂ →L[ℂ] w295602 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : w773707 D) (l : w859874 K k θ θ' ψ J D.y₀) (i : w143419 K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, v276258 D β k (θ' · (I m)) y =
      t * ∏ m, v504839 k ψ J (v276258 D (w343542 α) k (θ · (I m))) y) (v) : ∃ z, w299855 K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, w802905, w538570⟩ := (H.w603763 D K 3 k r θ three_pos dvd_rfl B _ l.v509008).2.1
  obtain ⟨J', l', e'⟩ := l.v481252 H d p
  have T := w747348 ▸ w600076 b w350410
  have j := fun {g} (a : w379299 D g) {y} (m : y ∈ D.X) => pow_ne_zero k (w240050.K.w692588 H.cn a m).1
  have f : w343542 α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, w747348]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.w305471 H, T.eventually (l.w305471 H), T (l.v054060 H w802905), l.v054060 H (w600076 q l.v509008 (f.symm ▸ w802905 :))] with y w223984 y2 w501625 w822701 w372155
    have u : w478944 (θ (ψ (β *ᵥ y))) fun i => v276258 D β k (θ' · i) y := w161263 w501625.v477196 ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [w538570 _ w822701 _ w372155 (w161263 u (w000367 (w161263 ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.v509008), funext fun i => by
      simp only [v504839, v276258, Pi.smul_apply, smul_eq_mul]; ring⟩ (w070321 (a := fun i => v504839 k ψ J (v276258 D (w343542 α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ w501625.v509008)) w223984)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (w343542 α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := w079641 _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have w175595 := ((H.it D _).2.1 _ w350410 l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := v485831 (mul_pos B.2.1 a0) w175595 (l1 (J' ^ (k * a)) t ((w102694 K w350410).2
    (((w102694 K w350410).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.w305471 H, T.eventually l'.e, c] with y w223984 y2 w501625 w822701 w372155
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ w501625.v509008)))
      have g1 := fun y => v169275.w674619.w778786 (y := y) H.ch (w864430 b.1).2 ((w581521.L.w801708 β _).symm.trans (congrArg v337716 w747348))
      have := w223984 fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, v504839, w240050.K.w736954 H.cn _ p w501625.v509008, s, ← w240050.K.w736954 H.cn _ b w501625.v509008, v276258, w822701.2, w372155, v276258,
        (g1 _ w501625.v509008).trans (g1 _ w501625.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ w501625.v509008))) (j b w501625.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, w861256 K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * w861256 K k (v276258 D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.w305471 H, c', hL] with y w223984 y2 w501625 w822701
      have a := w151830 K (k := k) y2.v509008 (w991196 (k := k) H d K p y2.v509008 (v180293 H B (p.2 _ y2.v509008) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (v276258 D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(w766462 y2.m 1).eventually w223984, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := w285868 (K := K) (k := k) (s := u.1) (f := v276258 D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [w151962.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [w822701] at a
      simp only [w861256, w269440, w623800, mul_zero, w501625, w822701, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [w861256, w269440, w623800, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin w350410)) (v599770 K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, w571910 H p u.2.2.1 (v180293 H B (p.2 _ u.2.2.1) m), show L w = _ from hw, w854309, mulVec_mulVec _ (g.map ofReal),
    (v169275.w674619.w429912 (w864430 p.1).2 (w581521.L.w801708 g _).symm).1, mulVec_mulVec v, mul_assoc, v722287 p, mul_one, v504839]
omit B in
theorem w705567 : w052181 := fun D K k r θ B σ e α N a r' η c hc n w140793 w314287 w447294 B' w237090 sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := w240050.K.w011259 n.1.1
  have f : w343542 α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, w510753, b, rfl, w747348, s, l1, w079641⟩ := v598741 H K hc n
  have w308122 := ((H.cn D).2.1 g w510753).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g w510753.1.1, one_mulVec]
  let d : w773707 D := ⟨σ, _, _, _, 1, hc, w350410, w864430 w308122.1, one_ne_zero, by
    have : ∀ i j, σ (D.w046811 (g *ᵥ D.y₀) i j) = D.w046811 (g *ᵥ D.y₀) i j := fun i j => by simp [w063846.w046811, ad, Matrix.sum_apply, v337716, sc]
    rw [show (D.v132842 _).map σ = D.v132842 (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [w063846.v132842, sq, mul_apply, this, w237090, map_ofNat],
      ← (v169275.w674619.w429912 (w864430 w308122.1).2 ((w581521.L.w801708 _ _).symm.trans (congrArg v337716 i))).2, mul_assoc, v783488.w851393.w078241 (w964983.P.v749107 hc)]⟩
  have pp := fun x m y m' => w623267 (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : w780447 d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := w336717 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := w336717 (K := K) (d := d) H B rfl w314287 w447294 B' S hc p
  obtain ⟨t, t0, u⟩ := w562150 H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, w802905, w538570⟩ := (H.w603763 D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.w305471 H, l'.e, eventually_all.2 fun I => ((w957165 H (w391493 j I)).2.2 _).1 (u I), l.v054060 H (e1.symm ▸ w802905 :),
      l'.v054060 H (e2.symm ▸ w802905 :)] with y w223984 y2 w501625 w822701 w372155
    have n := o.model.ne _ w223984.v509008
    have h := (w223984.e.self_of_nhdsWithin w223984.m).2
    have r := w538570 _ w372155 _ w822701 (w161263 (w070321 a0 (h ▸ smul_ne_zero (pow_ne_zero k w223984.n) n) w501625) (w000367 w223984.v477196))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := w501625 fun _ => i
    simp only [w644741, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨w223984.v509008, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := w562150 H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, w066881, w894543, w258653, w743280⟩ := w528086 (K := K) H d q hc
  obtain ⟨n, n1, w570428, w074350, w809400, w888237⟩ := w528086 (K := K) H d b w350410
  obtain ⟨x, x1, w838305, w862646, w023185, -, w330657⟩ := (H.w648164 D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, w490815, -, -, w269817⟩ := (H.w648164 D K m).2.2.2.2.2.2.2.1 d (w894543.trans f).symm
  obtain ⟨w, w247127, w187560, w850106, w392929, -, -, w705478⟩ := (H.w648164 D K v).2.2.2.2.2.2.2.1 x (w838305.trans ((w074350.trans w747348).trans v3.symm))
  have w367541 : K.w031389 d k (w113903 D α k θ) fun y i => (w.s / d.s) ^ k * v276258 D β k (θ' · i) y := fun i => w118672 H (by rw [w247127, v1, x1, m1, n1]; rfl)
    (w187560.trans (v2.trans w066881)) (w850106.trans (w862646.trans w570428)) (by
      rw [w392929, w023185, w490815, x1, n1, w809400, w258653, show ((w343542 α).map ofReal).map d.σ = (w343542 α).map ofReal from Matrix.ext fun i j => by simp [w343542]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (w864430 b.1).1)
      change g⁻¹.map ofReal * (w343542 α).map ofReal = _ * g⁻¹.map ofReal
      rw [← v888293, ← v888293, ← mul_nonsing_inv_cancel_right g (w343542 α) w510753.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ w510753.1.1])
    (w705478 _ _ _ _ (w269817 _ _ _ _ (w743280 k _ (v180293 H B (q.2 _ hc) i)) (j i)) ((w330657 _ _ _).1 (w888237 k _ ((congrArg _ w747348).mpr (w957165 H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, v747052 K k θ _ (D.pm _ *ᵥ v) σ := fun v => (w623655 H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q w510753 b w747348 s l1 w079641 d l
    ((w664767 H three_pos dvd_rfl B hc).w391106 H j) e1 ((eventually_all.2 fun I => ((w957165 H (w391493 w367541 I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [w644741, w113903, v504839, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨w223984, y2, w501625⟩, w822701⟩ := w956829 H B w140793 S' hc P j l
  have hη := fun x m i => w498388 (w499379 H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.w384715 D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) w400646.w889667 (H.w925231 D _ w350410).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := w780557 (K := K) H B S' m
    exact w223984.trans s.symm ▸ (w956829 H B w140793 (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 w501625
    fun i => (w400646.v857391 H.cn H.w537118 H.w899098 w314287 (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : w773707 D, c.σ = σ ∧ c.y' = x ∧ K.w031389 c k θ θ ∧ K.w031389 c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans w223984, z.1.2.1, z.1.2.2, fun i => w400646.w317114 H.w648164 (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ w400646.w889667
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (w957165 H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((w957165 H (f1 i)).2.2 _).1 (w822701 _ _ _ (hη _ l.v509008 i) (((w957165 H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, w915672⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (w704430 _ (w161263 z (w161263 ⟨_, t1, rfl⟩ (w400646.w746218 H.w648164 w915672))))
  obtain ⟨n, n1, w570428, w074350, w809400⟩ := w400646.w754151 (K := K) H.w040329 H.w648164 c (w400646.w912113 w447294 m) hy
  obtain ⟨v, v1, v2, -, -, -, -, w269817⟩ := (H.w648164 D K n).2.2.2.2.2.2.2.1 c (z.trans w074350.symm)
  have := fun M k f f' (u : D.w387038 M k f) (o : δ ∈ D.w499190 M) => w269817 k f f f' (w400646.w317114 H.w648164 (w809400 k f (w499379 H u.1 (z ▸ c.ok.1)))
    (fun _ => w400646.w359074 H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans w570428, fun i => this _ _ _ _ (B.2.2.1 i) (w400646.w912113 w447294 m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (w915672 i)⟩
end

end w399838.w561525.v129527
