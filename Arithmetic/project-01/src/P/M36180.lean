import P.M20449
import P.M68267
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185

open w938472 in
theorem w728966 : w240972 → w317489 := by
  intro o n N k d a b J _ U G Z ε w002935 pj s hs
  have fl := o.w214124
  have ge := o.w468464
  have gc := o.w441309
  have w553964 := o.w854356
  have nb := o.w002806
  classical
  have key := w996675 fl ge gc w553964 w002935 pj hs
  have w535036 := w002935.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (v667774 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A w657810 h => by
      filter_upwards [w535036, w873438 w002935 hs A w657810 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t w410407 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t w410407).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 w911673 h7 using fun x => (key x).2 δ δ0
  have w962180 : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, w807116, w785121⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (w962180 x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and w535036))
  choose e he using fun t : W => w938472.v831783 _ (w938472.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (w938472.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ v667774 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have w130284 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((w911673 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (w962180 x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have w785338 : (w130284 ⟨s, w785121⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, w785121⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show v667774 (G s) (ε s x) (ε s x)
    rw [← r]
    refine (w243459 (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := w991100 m.1
    rw [w815918]
    field_simp
    ring
  refine ⟨W, w785121, w807116, fun t m => (hW m).2.2, fun t => (w130284 t).homeoOfEquivCompactToT2, w785338, fun x t w714283 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW w714283).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod w807116), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (w911673 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, w714283⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).w499379 _]
  · obtain ⟨ht, w087246, w105579, w358612⟩ := h7 x₀ _ _ r.1
    have q : (w130284 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ w105579
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv w087246.2.1, w358612⟩

end w675311.w776185
