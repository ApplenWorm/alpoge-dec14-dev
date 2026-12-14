import P.M35730

noncomputable section

namespace w439130.w705092.w494574.v074912

open Set Filter Topology Metric
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)

theorem w910437 {B : Type} [TopologicalSpace B] {U : w166840 B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.w038698 β e σ r)
    (i : Fin k) : U.w650034 (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (w940834 (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [w000881] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have w926604 : MeromorphicAt (fun s => w946858 (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [w946858, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [w946858, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine w926604.congr ?_
    filter_upwards [w000881] with s hs
    exact ((hmem s hs).2).symm

theorem w344067 : w954935 := by
  intro _ w686179 hAB g n S₀ X _ U M ψ hg hU w245098 w365541 w121828 k β e σ r hE
  have w691869 := w910437 hE
  choose N E M' hM w472461 using fun i => w121828 (σ i) (w691869 i)
  have w473837 : ∀ x, (M x).w658876 = S₀ := fun x => (w365541 x).1.1.2.2.2
  choose v w961853 w023342 c hc0 w156420 using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (w365541 (σ i s)).2⟩
      have h := (w365541 (σ i s)).1
      simp only [Function.comp_apply, w473837]
      exact h)
  choose H hH using fun x =>
    ((w686179.w276170 g (M x).tow569116 (w365541 x).1.1.1 (w365541 x).2).1)
  have hwt : ∀ x, ((∑ a, v585129 (M x).tow569116 a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(w686179.w603025 g (M x).tow569116 (w365541 x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (w473837 x)
  obtain ⟨T, h, hT, w112154, hbasis⟩ := w686179.w901120 g X U (fun x => (M x).tow569116) S₀ hg hU
    (fun x => ⟨(w365541 x).1.1.1, (w365541 x).1.1.2.2.1, w473837 x, (w365541 x).2⟩)
    (fun j w => w245098 (Sum.inl (j, w)))
  have w114966 : ∀ (l : ℕ) t, ∃ ξ, U.w750543 ξ ∧ (∀ x ∈ U.v288850 t, ξ x = 1) ∧
      U.v296260 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + w772194.w142498 (U.p x)) ^ 2)) < ⊤ :=
    fun l => w686179.w113644 g l X (X × ℂ × ℂ) U T Prod.fst h H hT w112154
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have w800715 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [w156420 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := w686179.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE w800715 w114966
  refine ⟨b, v, ?_, fun i => ⟨w961853 i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := w472461 i
    simpa [hb, neg_div] using this
  · simpa [hb] using w023342 i p

end w439130.w705092.w494574.v074912
