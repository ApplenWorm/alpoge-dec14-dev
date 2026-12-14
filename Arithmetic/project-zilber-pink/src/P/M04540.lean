import P.M20876
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v783488.H
open w810138.w468798 w228282.w468798
open Matrix Complex Filter Topology Metric

variable {g : w207321} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 g d e)}
  {Γ : Subgroup (w467740 g)}

omit [Fintype d] in
theorem w773406 (j : w490032) (γ : w467740 g) {q : v996760 g e} (hq : v014755 γ q.1) :
    AnalyticAt ℂ (w468274 (e := e) γ) q :=
  (AnalyticAt.comp (f := fun q : v996760 g e => q.1) ((j g q.1).2 γ hq).1 analyticAt_fst).prod analyticAt_snd

omit [Fintype d] [Fintype e] in
theorem w749674 (j : w490032) (γ' γ : w467740 g) {q : v996760 g e} (hq : v014755 γ q.1) :
    w468274 (γ' * γ) q = w468274 γ' (w468274 γ q) := Prod.ext (((j g q.1).2 γ hq).2.2.2 γ').2 rfl

omit [Fintype d] [Fintype e] in
theorem w921153 (j : w490032) (q : v996760 g e) : w468274 1 q = q := Prod.ext (j g q.1).1 rfl

def w380327 (S : Set (w052118 g d e)) (D : Set (d → ℂ)) (σ : (d → ℂ) → v996760 g e) : Prop :=
  AnalyticOnNhd ℂ σ D ∧ ∀ w ∈ D, (w, σ w) ∈ S

theorem w380327.v089970 (j : w490032) (hc : w925139 h S Γ) {D : Set (d → ℂ)} {σ : (d → ℂ) → v996760 g e} (hσ : w380327 S D σ)
    {γ : w467740 g} (hγ : γ ∈ Γ) : w380327 S D fun w => w468274 γ (σ w) :=
  ⟨fun w hw => AnalyticAt.comp (f := σ) (w773406 j γ ((hc.mem _ (hσ.2 w hw)).2 γ hγ)) (hσ.1 w hw),
    fun w hw => hc.w050415 γ hγ _ (hσ.2 w hw)⟩

theorem w229921 (j : w490032) (hc : w925139 h S Γ) {w579066 : d → ℂ} (h0 : MvPolynomial.eval w579066 h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball w579066 r → ∃ σ, w380327 S (ball w579066 r) σ ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, hB, hp⟩ := hc.loc w579066 h0
  refine ⟨r, hr, fun p hS hb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, h1⟩ := hp p hS hb
  exact ⟨_, w380327.v089970 j hc (hB σ hσ) hγ, h1.symm⟩

theorem v076777 (hc : w925139 h S Γ) {w : d → ℂ} {σ : (d → ℂ) → v996760 g e} (hσ : ContinuousAt σ w)
    (hS : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S) : ∀ᶠ p in 𝓝 (w, σ w), p ∈ S → σ p.1 = p.2 := by
  obtain ⟨W, hW, hi⟩ := hc.inj _ hS.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S ∩ W :=
    hS.and ((continuousAt_id.prodMk hσ).eventually (p := fun p => p ∈ W) hW)
  have h2 : Tendsto (fun p : w052118 g d e => p.1) (𝓝 (w, σ w)) (𝓝 w) := continuousAt_fst
  filter_upwards [hW, h2.eventually h1] with p hp hp' hpS
  exact congrArg Prod.snd (hi hp' ⟨hpS, hp⟩ rfl)

theorem w380327.v076777 (hc : w925139 h S Γ) {D : Set (d → ℂ)} (hD : IsOpen D) {σ : (d → ℂ) → v996760 g e} (hσ : w380327 S D σ)
    {p : w052118 g d e} (hw : p.1 ∈ D) (hp : σ p.1 = p.2) : ∀ᶠ q in 𝓝 p, q ∈ S → q.1 ∈ D ∧ σ q.1 = q.2 := by
  have h1 := H.v076777 hc (hσ.1 _ hw).continuousAt (Filter.mem_of_superset (hD.mem_nhds hw) hσ.2)
  rw [hp] at h1
  filter_upwards [h1, (hD.preimage continuous_fst).mem_nhds hw] with q h2 h3 h4
  exact ⟨h3, h2 h4⟩

theorem w380327.v584265 (hc : w925139 h S Γ) {w579066 : d → ℂ} {r : ℝ} {σ σ' : (d → ℂ) → v996760 g e} (hσ : w380327 S (ball w579066 r) σ)
    (hσ' : w380327 S (ball w579066 r) σ') {w : d → ℂ} (hw : w ∈ ball w579066 r) (he : σ w = σ' w) :
    Set.EqOn σ σ' (ball w579066 r) := by
  refine hσ.1.eqOn_of_preconnected_of_eventuallyEq hσ'.1 (convex_ball w579066 r).isPreconnected hw ?_
  have h1 := (continuousAt_id.prodMk (hσ'.1 w hw).continuousAt).eventually
    (hσ.v076777 hc isOpen_ball (p := (w, σ' w)) hw he)
  filter_upwards [h1, isOpen_ball.mem_nhds hw] with y h2 h3
  exact (h2 (hσ'.2 y h3)).2

theorem w565554 : w693615 := by
  intro j g d e _ _ h S Γ hc w579066 h0
  obtain ⟨r, hr, hp⟩ := w229921 j hc h0
  have hm := mem_ball_self (x := w579066) hr
  by_cases w713276 : ∃ q, (w579066, q) ∈ S
  swap
  · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (ball_mem_nhds w579066 hr) ?_).to_isEvenlyCovered_preimage
    refine Set.eq_empty_of_forall_notMem fun p hb => w713276 ?_
    obtain ⟨σ, hσ, -⟩ := hp p.1 p.2 hb
    exact ⟨_, hσ.2 _ hm⟩
  obtain ⟨q0, w190203⟩ := w713276
  obtain ⟨ι, v, w573381, hi, hs⟩ : ∃ (ι : Type) (v : ι → v996760 g e), (∀ i, (w579066, v i) ∈ S) ∧ Function.Injective v ∧
      ∀ q, (w579066, q) ∈ S → ∃ i, v i = q :=
    ⟨{q // (w579066, q) ∈ S}, Subtype.val, fun i => i.2, Subtype.val_injective, fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩
  choose σ hσ w732630 using fun i => hp _ (w573381 i) hm
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  haveI : Nonempty ι := ⟨(hs q0 w190203).choose⟩
  haveI : Nonempty ((d → ℂ) → S) := ⟨fun _ => ⟨_, w190203⟩⟩
  refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun p : S => p.1.1)
    (fun i => {p : S | p.1.1 ∈ ball w579066 r ∧ σ i p.1.1 = p.1.2}) (ball w579066 r) isOpen_ball ?_ ?_ ?_ ?_ ?_)
    hm).to_isEvenlyCovered_preimage
  · intro i W hW
    refine ⟨fun ho => (ho.preimage (by fun_prop)).inter (isOpen_iff_mem_nhds.2 fun p hp' => ?_),
      fun ho => isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · exact (continuous_subtype_val.continuousAt.eventually ((hσ i).v076777 hc isOpen_ball hp'.1 hp'.2)).mono
        fun q hq => hq q.2
    · obtain ⟨O, hO, w494166⟩ := isOpen_induced_iff.1 ho
      have h1 : (w, σ i w) ∈ O := by
        have : (⟨_, (hσ i).2 w (hW hw)⟩ : S) ∈ Subtype.val ⁻¹' O := w494166 ▸ ⟨hw, hW hw, rfl⟩
        exact this
      filter_upwards [(continuousAt_id.prodMk ((hσ i).1 w (hW hw)).continuousAt).eventually
        (p := fun p => p ∈ O) (hO.mem_nhds h1), isOpen_ball.mem_nhds (hW hw)] with y h2 h3
      have : (⟨_, (hσ i).2 y h3⟩ : S) ∈ Subtype.val ⁻¹' O := h2
      rw [w494166] at this
      exact this.1
  · intro i p hp' q hq hpq
    refine Subtype.ext (Prod.ext hpq ?_)
    rw [← hp'.2, ← hq.2]
    exact congrArg _ hpq
  · intro i w hw
    exact ⟨⟨_, (hσ i).2 w hw⟩, ⟨hw, rfl⟩, rfl⟩
  · intro i k hik
    refine Set.disjoint_left.2 fun p h1 h2 => hik (hi ?_)
    exact (w732630 i).symm.trans (((hσ i).v584265 hc (hσ k) h1.1 (h1.2.trans h2.2.symm) hm).trans (w732630 k))
  · intro p hb
    obtain ⟨τ, hτ, h1⟩ := hp p.1 p.2 hb
    obtain ⟨i, h2⟩ := hs _ (hτ.2 _ hm)
    exact Set.mem_iUnion.2 ⟨i, hb, ((hσ i).v584265 hc hτ hm ((w732630 i).trans h2) hb).trans h1⟩

theorem w874942 : Convex ℝ v017302 := convex_halfSpace_im_gt 0
theorem w385724 : IsOpen v017302 := isOpen_lt continuous_const continuous_im

theorem w811181 : w673058 := by
  intro j w909598 g d e _ _ h S Γ hc f hf w713276 u0 hu0 q hq
  classical
  haveI := w874942.contractibleSpace ⟨u0, hu0⟩
  haveI := w874942.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := (w909598 g d e h S Γ hc).existsUnique_continuousMap_lifts
    (⟨v017302.restrict f, hf.continuousOn.restrict⟩ : C(v017302, d → ℂ)) (a₀ := ⟨u0, hu0⟩) (e₀ := ⟨_, hq⟩) rfl
    fun a => w713276 a.1 a.2
  let β : ℂ → v996760 g e := fun u => if hu : u ∈ v017302 then (F ⟨u, hu⟩).1.2 else q
  have hβ : ∀ u : v017302, (f u, β u) = (F u).1 := fun u => Prod.ext (congrFun hF u).symm (dif_pos u.2)
  have hS : ∀ u ∈ v017302, (f u, β u) ∈ S := fun u hu => (hβ ⟨u, hu⟩).symm ▸ (F ⟨u, hu⟩).2
  have hcont : ContinuousOn (fun u => (f u, β u)) v017302 :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp F.continuous).congr fun u => (hβ u).symm)
  refine ⟨β, fun u hu => ?_, ?_, hS⟩
  · obtain ⟨r, hr, hp⟩ := w229921 j hc (w713276 u hu)
    obtain ⟨σ, hσ, h1⟩ := hp _ (hS u hu) (mem_ball_self hr)
    refine (AnalyticAt.comp (f := f) (hσ.1 _ (mem_ball_self hr)) (hf u hu)).congr ?_
    filter_upwards [(hcont.continuousAt (w385724.mem_nhds hu)).eventually
      (hσ.v076777 hc isOpen_ball (mem_ball_self hr) h1), w385724.mem_nhds hu] with y h2 h3
    exact (h2 (hS y h3)).2
  · have := congrArg Prod.snd (hβ ⟨u0, hu0⟩)
    rw [h0] at this
    exact this

theorem w873563 : w651484 := by
  intro j g d e _ _ h S Γ hc hconn F hF ⟨w579066, w118748, h1, h2⟩
  let Z : w052118 g d e → Prop := fun p => ∀ᶠ q in 𝓝 p, q ∈ S → F q = 0
  have key : ∀ p ∈ S, ∀ᶠ p' in 𝓝[S] p, (Z p ↔ Z p') := fun p hp => by
    obtain ⟨r, hr, hs⟩ := w229921 j hc (hc.mem p hp).1
    obtain ⟨σ, hσ, h3⟩ := hs p hp (mem_ball_self hr)
    have han : AnalyticOnNhd ℝ (fun w => F (w, σ w)) (ball p.1 r) := fun w hw =>
      AnalyticAt.comp (f := fun w => (w, σ w)) (hF _ (hσ.2 w hw))
        (analyticAt_id.prod (hσ.1 w hw).restrictScalars)
    have w512847 : ∀ q : w052118 g d e, q.1 ∈ ball p.1 r → σ q.1 = q.2 → (Z q ↔ ∀ w ∈ ball p.1 r, F (w, σ w) = 0) := by
      intro q hq hq'
      refine ⟨fun hz => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hq ?_,
        fun hz => (hσ.v076777 hc isOpen_ball hq hq').mono fun y hy hyS => ?_⟩
      · have h4 : Tendsto (fun w => (w, σ w)) (𝓝 q.1) (𝓝 q) := by
          have := (continuousAt_id.prodMk (hσ.1 _ hq).continuousAt).tendsto
          simp only [id, hq'] at this
          exact this
        filter_upwards [h4.eventually hz, isOpen_ball.mem_nhds hq] with w h5 w911673
        exact h5 (hσ.2 w w911673)
      · have := hz _ (hy hyS).1
        rwa [(hy hyS).2] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hσ.v076777 hc isOpen_ball (mem_ball_self hr) h3),
      self_mem_nhdsWithin] with q h4 h5
    rw [w512847 p (mem_ball_self hr) h3, w512847 q (h4 h5).1 (h4 h5).2]
  have h0 : Z (w579066, w118748 w579066) := by
    have h4 : Tendsto (fun p : w052118 g d e => p.1) (𝓝 (w579066, w118748 w579066)) (𝓝 w579066) := continuousAt_fst
    filter_upwards [v076777 hc h1 (h2.mono fun _ h => h.1), h4.eventually h2] with q h5 w911673 h7
    have := w911673.2
    rwa [h5 h7] at this
  intro p hp
  have := hconn.induction₂ (fun p p' => Z p ↔ Z p') key (fun _ _ _ _ _ _ a b => a.trans b)
    (fun _ _ _ _ a => a.symm) h2.self_of_nhds.1 hp
  exact (this.1 h0).self_of_nhds hp

theorem w572366 : w526327 := by
  intro w649652 g d e _ _ h S Γ hc ⟨p, hp⟩ w hw
  have := (w649652 d h hc.ne).isPreconnected.induction₂ (fun w w' => (∃ q, (w, q) ∈ S) ↔ ∃ q, (w', q) ∈ S)
    (fun w hw => by
      obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc w hw
      have : ∀ y ∈ ball w r, ∀ y' ∈ ball w r, (∃ q, (y, q) ∈ S) → ∃ q, (y', q) ∈ S := by
        rintro y hy y' hy' ⟨q, hq⟩
        obtain ⟨-, -, σ, hσ, -⟩ := hs _ hq hy
        exact ⟨_, (hB σ hσ).2 y' hy'⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hr)] with y hy
      exact ⟨this _ (mem_ball_self hr) _ hy, this _ hy _ (mem_ball_self hr)⟩)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (hc.mem p hp).1 hw
  exact this.1 ⟨p.2, hp⟩

end w581521.v783488.H




