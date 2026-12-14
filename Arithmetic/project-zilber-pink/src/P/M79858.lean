import P.M15591
import P.M87772
import P.M58527
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)

section
variable (w266215 : w468798.w490032) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (w467740 G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} (hc : w925139 h S Γ)
include w266215 hc
theorem w614185 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : w467740 G} (hγ : γ ∈ Γ) {σ : E → v996760 G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => w468274 γ (σ y)) x :=
  (((w266215 G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem w087965 (γ : w467740 G) {δ : w467740 G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : v996760 G e} (hq : (w, q) ∈ S) :
    w468274 (γ * δ) q = w468274 γ (w468274 δ q) := by
  rw [w468274, w468274, w468274, (((w266215 G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem w402693 (q : v996760 G e) : w468274 1 q = q := by rw [w468274, (w266215 G q.1).1]
theorem w373085 {δ : w467740 G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : v996760 G e} (hq : (w, q) ∈ S) : w468274 δ⁻¹ (w468274 δ q) = q := by
  rw [← w087965 w266215 hc _ hδ hq, inv_mul_cancel, w402693 w266215]
theorem w356018 {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → v996760 G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => w468274 γ (σ x), fun x hx => w614185 w266215 hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.w050415 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem w581718 (w909598 : w468798.w451262) (w454045 : w123512) (w425815 : w613543) (w261685 : w614027) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → w953472 h b o) (ho : eval o D ≠ 0) (q q' : v996760 G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (w628036 S b o Set.univ) (0, q) (0, q') := by
  have w321856 : w527224.w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := w321856.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → v996760 G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := w356018 w266215 hc (w321856.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let w972389 : w052118 G d e → v996760 G e → Prop := fun p w087246 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (w628036 S b (p'.1 - b) Set.univ) (1, p'.2) (0, w087246)
  have A1 : ∀ p ∈ S, ∃ w087246, w972389 p w087246 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨w087246, w911673⟩ := w261685 d _ h S b p.1 r σ w321856 hb hr h1 h2
    refine ⟨w087246, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually w911673] with p' a1 a2
    rwa [a1] at a2
  have w800264 : ∀ p ∈ S, ∀ w087246 w105579, w972389 p w087246 → w972389 p w105579 → JoinedIn (w628036 S b o Set.univ) (0, w087246) (0, w105579) := by
    intro p hp w087246 w105579 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((w425815 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact w454045 d _ h D S b w087246 w105579 w321856 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have w029086 : ∀ q, (b, q) ∈ S → w972389 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : v383305, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ w087246 w105579, w972389 p w087246 → w972389 p' w105579 → JoinedIn (w628036 S b o Set.univ) (0, w087246) (0, w105579))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 w087246 w105579 a1 a2 => ?_) (fun x y _ _ h1 w087246 w105579 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (w029086 q hq) (w029086 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy w087246 w105579 a1 a2
    exact (w800264 x hx _ _ a1 h0).trans (w800264 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem w426365 (w158765 : w758923) {f : w541248 G → w541248 G'} {π : Γ →* w467740 G'} {R : ℝ} (hf : w726812 S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : w541248 G' → w541248 G''), AnalyticOnNhd ℂ F (w624951 G') →
        Set.MapsTo F (w624951 G') (w624951 G'') → Eqv 3 (sym (F (f (w468274 γ q').1))) (sym (F (f (w468274 γ q).1))) := by
  obtain ⟨r, hr, H⟩ := w356018 w266215 hc hb
  have m1 := min_le_left r 1
  have w066881 := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, w660186, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have w308160 : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (w308160 t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, w660186 b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => w468274 γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    w614185 w266215 hc hγ (h1 t ht) (w660186 _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (w468274 γ (σ (b + t • (w - b)))).1 ∈ w624951 G' := fun t ht =>
    hf.mem (b + t • (w - b), w468274 γ (σ (b + t • (w - b)))) (hc.w050415 γ hγ _ (w660186 _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [w308160 t ht]))
  have w112801 : w901829.v014755 ⟨0, 2, fun t => F (f (w468274 γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.w464246.comp (w768494 h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := w158765 G'' _ w112801 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem w502801 (uniq : w312634) (lift : w976268) (b o : d → ℂ) (hP : (w095070 h b o).Finite) (hn : (w095070 h b o).Nonempty) :
    ∃ σ : ℂ × v996760 G e → ℂ → v996760 G e, let P := w095070 h b o
    let r : ℂ × v996760 G e → ℂ × v996760 G e → Prop := fun p q => w092135 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ w628036 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, w468274 γ p.2) (q.1, w468274 γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, w468274 γ p.2)) (fun t => w468274 γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (w628036 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w628036 S b o A ∧ y ∈ w628036 S b o A) p q := by
  have hnot : ∀ p ∈ w628036 S b o Set.univ, p.1 ∉ w095070 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ w628036 S b o Set.univ, 0 < infDist p.1 (w095070 h b o) := fun p hp => w965933 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ w628036 S b o Set.univ, ∃ β : ℂ → v996760 G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (w095070 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (w095070 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have w039537 : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q → q ∈ w628036 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.v903242 hP hn)⟩
  have agree : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := w039537 p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.v903242 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have w419095 : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).v903242 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ w628036 S b o Set.univ, ∀ γ ∈ Γ, (p.1, w468274 γ p.2) ∈ w628036 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.w050415 γ hγ _ hp.2⟩
  have inv : ∀ p ∈ w628036 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, w468274 γ p.2)) (fun t => w468274 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (w614185 w266215 hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.w050415 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (w468274 γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨w674956 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨w419095 p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.v903242 hP hn)).trans (congrArg (w468274 γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, w672386⟩
  have hu : ∀ t, c t ∈ w628036 S b o Set.univ := fun t => ⟨trivial, (w672386 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : v383305 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w628036 S b o A ∧ y ∈ w628036 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have w915672 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    w915672.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t w747348 w583709 w462446
  have w825371 := w674956 hP hn (hnot _ (hu s)) w747348.le
  have hr : r (c s) (c t) :=
    ⟨w825371, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (w825371.v903242 hP hn), w462446⟩ ⟨(hu t).2, w583709⟩ rfl)⟩
  exact ⟨.single ⟨hr, w672386 s, w672386 t⟩, .single ⟨w419095 _ (hu s) _ hr, w672386 t, w672386 s⟩⟩

@[reducible] def w992085 (b o : d → ℂ) : MulAction Γ (w628036 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, w468274 γ.1 x.1.2), trivial, hc.w050415 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, w468274 1 x.1.2) = x.1 by rw [w402693 w266215])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, w468274 (γ.1 * δ.1) x.1.2) = (x.1.1, w468274 γ.1 (w468274 δ.1 x.1.2)) by
    rw [w087965 w266215 hc _ δ.2 x.2.2])
end

include w266215 in
theorem w159904 (w684294 : w468798.w526187) (uniq : w312634) {h : MvPolynomial (Option d) ℂ} {S : Set (w052118 G (Option d) e)}
    (hc : w925139 h S Γ) {X r : ℝ} {y : d → ℂ} (hO : w080832 X S Γ) (w713276 : ∀ u ∈ v017302, eval (w617739 r y u) h ≠ 0) :
    (∀ u ∈ v017302, ∀ q, (w617739 r y u, q) ∈ S → ∃ β, v782116 S r y β ∧ β u = q) ∧
    ∀ β, v782116 S r y β → (∀ β', v782116 S r y β' → ∀ γ ∈ Γ, β' I = w468274 γ (β I) → ∀ u ∈ v017302, β' u = w468274 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ v017302, β (u + m) = w468274 T (β u) := by
  classical
  have hact : ∀ β, v782116 S r y β → ∀ γ ∈ Γ, v782116 S r y fun u => w468274 γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => w614185 w266215 hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.w050415 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', v782116 S r y β → v782116 S r y β' → ∀ u ∈ v017302, β u = β' u → Set.EqOn β β' v017302 :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ v017302 (w617739 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (w656145 r y v017302).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I w056380 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := w684294 G _ e h S Γ hc _ (w656145 r y v017302) w713276 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, w264725⟩ := hO (w617739 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, w468274 γ (β (I + j)) ∈ T := fun j =>
    w264725 _ (by rw [← w009159 r y I j]; exact hβ.2 _ (w645110 _ w056380 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, w468274 (γ j) (β (I + j)) = w468274 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ v017302, β (u + m) = w468274 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => w645110 u hu m,
      fun u hu => by rw [← w009159 r y u m]; exact hβ.2 _ (w645110 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (w645110 _ w056380 j) ?_
    rw [w087965 w266215 hc _ (hγ _) (hβ.2 _ (w645110 _ w056380 j)), e0, w373085 w266215 hc (hγ _) (hβ.2 _ (w645110 _ w056380 _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → w468274 (γ j) (β (I + j)) = w468274 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ v017302, β (u + m) = w468274 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => w468274 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem w321059 (w266215 : w468798.w490032) (w909598 : w468798.w451262) (uniq : w312634) (w620623 : w976268) (move : w042696) (two : w616915) (w942729 : w481345) (ch : w722121) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (w052118 G d e)) (Γ : Subgroup (w467740 G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : w541248 G → w541248 G') (π : Γ →* w467740 G'),
    w925139 h S Γ → w726812 S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (w095070 h b o).Finite → (w095070 h b o).Nonempty →
    w615345 (w095070 h b o) ρ → 1 ≤ Y → ((w095070 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → w080832 Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → v996760 G e) (a : w901829 G') (k : ℕ), a.v014755 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | w175802 v393366 k a (a.map (w177209 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', w175802 v393366 k a a' ∧ a'.β a'.c = w177209 (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY w981415 hρ w168412 ⟨q₀, hq₀⟩ hj => ?_⟩
  have w321856 : w527224.w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := w502801 w266215 hc uniq w620623 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ w628036 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [w628036]
  let act := w992085 w266215 hc b o
  let el : w628036 S b o Set.univ → w901829 G' := fun p => ⟨p.1.1, infDist p.1.1 (w095070 h b o), fun t => f (σ p.1 t).1⟩
  let r : w628036 S b o Set.univ → w628036 S b o Set.univ → Prop := fun p q =>
    w092135 (w095070 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : w628036 S b o Set.univ) s, w175802 (w092135 (w095070 h b o)) k x.1.1 s →
      ∃ y : w628036 S b o Set.univ, y.1.1 = s ∧ w175802 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, w575020.1 hs, w575020.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := w879376.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.v903242 hP hn)⟩, rfl, w879376.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, w857782, -, w828013⟩ := w168412 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (w628036 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : w628036 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) w857782, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : w628036 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := w942729 Γ (w628036 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ w717044 (w095070 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY w981415 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' w321856 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := w828013 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have w560602 : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨w979360, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (w095070 h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have w314287 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (w095070 h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : w628036 S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).v014755 := fun x hx =>
    ⟨w965933 hP hn (H1 _ x.2).1.1.1, hf.w464246.comp (w768494 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, w175802 r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ w175802 v393366 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← w575020.1 hy]; exact ⟨by simpa using w314287, w575020.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := w879376.1 hy
      obtain ⟨a3, w560602⟩ := ih (by omega) x a1
      have w531508 := (lipschitz_infDist_pt (w095070 h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at w531508
      have w142267 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have w747348 := a2.1.2.2
        have w583709 := min_le_left (infDist x.1.1 (w095070 h b o)) (infDist y.1.1 (w095070 h b o))
        have w462446 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at w462446
        have w810668 : 0 ≤ infDist x.1.1 (w095070 h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 w531508).1, norm_nonneg x.1.1]
      exact ⟨w142267, w879376.2 ⟨_, w560602, ok x (a3.trans (up k (by omega))), ok y (w142267.trans (up _ hk)), a2.1.2.2, w531508,
        fun t ht => congrArg (fun q : v996760 G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, w175802 r K f₀ (γ • x) → w175802 v393366 (K + 1) (el f₀) ((el x).map (w177209 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine w879376.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.w163620 γ _ ((H1 _ x.2).2.1 t ht)
    have w560602 : σ (x.1.1, w468274 γ.1 x.1.2) t = w468274 γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, w468274 γ.1 x.1.2) t).1 = w177209 (π γ) (f (σ x.1 t).1)
    rw [w560602]
    exact a3
  have w966260 : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := w314287.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ w966260, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ w966260 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (w979360.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : v996760 G e => w177209 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end w228282.w642562
