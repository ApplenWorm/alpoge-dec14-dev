import P.M86833
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

theorem w971596 : w140994 := by
  intro w030712 w909598 w454045 w425815 w261685 g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have w321856 : w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := w321856.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → v996760 g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := w498258 w030712 hc hH (w321856.1 p hp)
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
  let w972389 : w052118 g d e → v996760 g e → Prop := fun p w087246 =>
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

end w810138.w527224
