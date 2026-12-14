import P.M23222

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.S
open Matrix Complex Filter Topology MvPolynomial
open w964983 (v930430)
open w964983.P (E w902096 w171605 w667821 w611667 w893910 w350410)
variable {D : w063846} (K : w151962 D) {x y : w295602 D.n ℝ} {f : w585939 D} {k m r : ℕ} {S : Set (w295602 D.n ℝ)} {s : ℂ}

theorem lam (it : w291498) (w367541 : w410158) (f670928 : w612598) (w419095 : w777587) (pf : w682469) (w309973 : w775187) (sp : w830746) (un : w747509) : w111948 := by
  intro D K k r θ bs σ θ' h
  obtain ⟨e, he, -⟩ := f670928 D
  have u : ∀ x d d', w588642 K k θ θ' σ x d → w588642 K k θ θ' σ x d' → K.lam d ^ k = K.lam d' ^ k := fun x d d' a b =>
    (un D K k r θ bs e d' d θ' he b.2.2 (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) a.2.2).1
  have J := fun c => (w367541 D K c).2.2.2.1
  refine fun x d x' d' a b => isPreconnected_connectedComponentIn.induction₂ (fun x x' => ∀ d d', w588642 K k θ θ' σ x d →
    w588642 K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k) (fun x hx => ?_) (fun _ y _ _ v _ p q d d' a b =>
      let ⟨c, w⟩ := h y v; (p d c a w).trans (q c d' w b)) (fun _ _ _ _ p d d' a b => (p d' d b a).symm)
    (a.2.1 ▸ d.ok.2.1) (b.2.1 ▸ d'.ok.2.1) d d' a b
  obtain ⟨c, rfl, rfl, w630743⟩ := h x hx
  obtain ⟨⟨𝒢, -, g1, g2⟩, -⟩ := w419095 D K k r θ bs
  obtain ⟨⟨m, G⟩, w731638, n⟩ := g2 _ c.ok.1
  choose G' w030712 using fun a b => (w309973 D K _ _ _ c.ok.1 ((pf D K k r θ bs _ c.ok.1 m).2 G (g1 _ w731638) a b)).1 c rfl
  have t := fun a b => (it D _).2.1 _ hx (J c _ _ _ (w030712 a b)).2.1
  have n' : (of (G' · · c.y')).det ≠ 0 := fun z => (map_ne_zero c.σ).2 n (by
    rw [c.σ.map_det, show c.σ.mapMatrix (G c.y) = c.s ^ (k * m) • of (G' · · c.y') from
      Matrix.ext fun a b => (J c _ _ _ (w030712 a b)).2.2.1, det_smul, z, mul_zero])
  have w130284 : ContinuousWithinAt (fun x => (of (G' · · x)).det) D.X c.y' := (Continuous.matrix_det continuous_id).continuousAt
    |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => (t a b).1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (((Ab.w538269 K.tow122178 hx).eventually ((w130284.tendsto.eventually_ne n').and
    (eventually_all.2 fun a => eventually_all.2 fun b => (t a b).2.1))).and (K.op.1.eventually_mem (K.bij.2 _ hx).1))
  have op : v522024 D (K.pt '' Metric.ball (K.cd c.y') ε) := by
    rintro _ ⟨v, a, rfl⟩
    have b := K.bij.1 v (hε v a).2
    exact ⟨b.1, (Ab.w889202 K.tow122178 b.1).2 (b.2.symm ▸ (Metric.isOpen_ball.eventually_mem a).mono fun w q => ⟨w, q, rfl⟩)⟩
  have m0 : c.y' ∈ K.pt '' Metric.ball (K.cd c.y') ε := ⟨_, Metric.mem_ball_self ε0, (K.bij.2 _ hx).2.1⟩
  refine Eventually.mono (op _ m0).2 fun x' v d d' a b => ?_
  obtain ⟨d'', w747348, -, w583709, w462446, -, w810668⟩ := (sp D K k r θ bs c θ' m G (fun x => of (G' · · x)) _ (g1 _ w731638) w630743 w030712 op
    ((convex_ball _ _).isPreconnected.image _ (K.w464246.1.continuousOn.mono fun v a => (hε v a).2)) m0 (fun x v =>
      ⟨fun i => let ⟨d, w⟩ := h x (op x v).1; w.2.1 ▸ (J d _ _ _ (w.2.2 i)).2.1,
        let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.2⟩) x' v).2 d'.y d'.ok.1 (let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.1)
    ⟨d'.s ^ k, pow_ne_zero _ d'.ok.2.2.2.1, funext fun i => b.1 ▸ b.2.1 ▸ (J d' _ _ _ (b.2.2 i)).2.2.1⟩
  exact (u _ _ _ a ⟨rfl, rfl, w630743⟩).trans (w810668.symm.trans (u _ _ _ ⟨w747348, w583709, w462446⟩ b))

end w581521.w240050.S
