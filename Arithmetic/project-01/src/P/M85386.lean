import P.M62199
import P.M39323

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace w675311.w776185
namespace w260135
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Z₀ Z : w990568 n}

theorem w237927 (Φ : Z₀.M ≃ₜ Z.M) (c : w289150 n Z.M) (x : Z₀.M) : v037707 Φ c x = c (Φ x) := rfl

theorem w695147 {Φ : Z₀.M ≃ₜ Z.M} {c : w289150 n Z.M} {x : Z₀.M} : x ∈ (v037707 Φ c).source ↔ Φ x ∈ c.source := by
  simp [v037707]

theorem w775931 (Φ : Z₀.M ≃ₜ Z.M) (c : w289150 n Z.M) : (v037707 Φ c).target = c.target := by
  simp [v037707]

theorem w322883 (Φ : Z₀.M ≃ₜ Z.M) (c c' : w289150 n Z.M) (y : E n) : v159054 (v037707 Φ c) (v037707 Φ c') y = v159054 c c' y := by
  have e : (v037707 Φ c') ∘ (v037707 Φ c).symm = c' ∘ c.symm := by
    funext z
    change c' (Φ (Φ.symm (c.symm z))) = c' (c.symm z)
    rw [Φ.apply_symm_apply]
  unfold v159054
  rw [e]

theorem w671129 (Φ : Z₀.M ≃ₜ Z.M) (c : w289150 n Z.M) (B : Set Z.M) : v037707 Φ c '' (Φ ⁻¹' B) = c '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Φ.symm z, ?_, ?_⟩
    · rw [Set.mem_preimage, Φ.apply_symm_apply]
      exact hz
    · rw [w237927, Φ.apply_symm_apply]

def v132842 (G : w451715 n V) (Φ : Z₀.M ≃ₜ Z.M) (u : Z.M → V) (x : Z₀.M) : V :=
  G.Γ (w255332 (v037707 Φ (chartAt (E n) (Φ x))) (v037707 Φ (chartAt (E n) (Φ x)) x)) (u (Φ x))

theorem v738330 (H : v285448) (Z : w990568 n) : ∃ (m : ℕ) (c : Fin m → w289150 n Z.M) (A : Fin m → Set (E n)),
    (∀ l, w091285 (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) ∧ ∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l := by
  obtain ⟨m, c, A, χ, hp⟩ : ∃ (m : ℕ) (c : Fin m → w289150 n Z.M) (A : Fin m → Set (E n)) (χ : Fin m → E n → ℝ),
      w442380 Z c A χ := by
    obtain ⟨m, x, A, χ, hp, -⟩ := H.w799655.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
      fun x => ⟨Z.w499379 x, mem_chart_source _ _, univ_mem⟩
    exact ⟨m, _, A, χ, hp⟩
  refine ⟨m, c, A, fun l => ⟨((H.D1 n Z).1 _ (hp.w499379 l)).1, (hp.test l).1, hp.sub l⟩, fun z => ?_⟩
  by_contra hn
  have e : ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) z = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hz : z ∈ (c l).source
    · have h0 : χ l (c l z) = 0 := (hp.test l).2.2 _ fun hA => hn ⟨l, hz, hA⟩
      rw [Set.indicator_of_mem hz, h0]
      norm_num
    · exact Set.indicator_of_notMem hz _
  exact zero_ne_one (e.symm.trans (hp.sum z))

variable [FiniteDimensional ℂ V]

theorem w967492 (H : v285448) (G : w451715 n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : w826695 Φ) (u : Z.M → V) {c : w289150 n Z.M} (hc : w091285 c)
    {y : E n} (hy : y ∈ c.target) : G.rep (v132842 G Φ u) (v037707 Φ c) y = G.rep u c y := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, Φ x ∈ c.source ∧ y = c (Φ x) :=
    ⟨Φ.symm (c.symm y), by rw [Φ.apply_symm_apply]; exact c.map_target hy, by rw [Φ.apply_symm_apply, c.right_inv hy]⟩
  have h1 : w091285 (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.w499379 (Φ x))).1
  have b := ((H.w047994 n Z₀ Z Φ).1 hΦ).2
  have m1 : x ∈ (v037707 Φ (chartAt (E n) (Φ x))).source := w695147.2 (mem_chart_source _ _)
  have e1 := (((H.D2 n V G Z₀).1 (v132842 G Φ u) x).2 _ (b c hc) (w695147.2 hx)).2 _ (hΦ (Φ x)) m1
  have e2 := (((H.D2 n V G Z).1 u (Φ x)).2 c hc hx).2 _ h1 (mem_chart_source _ _)
  have w694113 : G.rep (v132842 G Φ u) (v037707 Φ (chartAt (E n) (Φ x))) (v037707 Φ (chartAt (E n) (Φ x)) x) = u (Φ x) := by
    have i := ((H.D1 n Z₀).2.2.1 _ (hΦ (Φ x)) _ ((v037707 Φ (chartAt (E n) (Φ x))).map_source m1)).2.1
    have g := H.G2 n V G
    unfold w451715.rep
    rw [(v037707 Φ (chartAt (E n) (Φ x))).left_inv m1]
    unfold v132842
    change (G.Γ _ * G.Γ _) (u (Φ x)) = _
    rw [← g.2.1, i, g.1]
    rfl
  rw [w694113, w322883, w237927] at e1
  rw [e1, e2, ((H.D2 n V G Z).1 u (Φ x)).1]

theorem w432169 (H : v285448) (G : w451715 n V) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : w826695 Φ) {u : Z.M → V} (hu : w789560 (G.rep u)) :
    w789560 (G.rep (v132842 G Φ u)) := by
  refine (H.D2 n V G Z₀).2.1 _ fun x => ⟨v037707 Φ (chartAt (E n) (Φ x)), hΦ _, w695147.2 (mem_chart_source _ _), ?_⟩
  have h1 : w091285 (chartAt (E n) (Φ x)) := ((H.D1 n Z).1 _ (Z.w499379 (Φ x))).1
  have hy : chartAt (E n) (Φ x) (Φ x) ∈ (chartAt (E n) (Φ x)).target := mem_chart_target _ _
  rw [w237927]
  refine (((H.D2 n V G Z).2.2.1 u hu).2 _ h1 _ hy).1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) (Φ x)).open_target.mem_nhds hy] with y hy' using w967492 H G hΦ u h1 hy'

theorem v044035 (H : v285448) (G : w451715 n V) (K₀ : v827334 G Z₀) (K : v827334 G Z) (Φ : Z₀.M ≃ₜ Z.M) (hΦ : w826695 Φ) :
    ∃ e, w714790 K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v := by
  have w942729 : ∀ s, w789560 (G.rep (K.ι s)) := fun s => (K.range _).1 ⟨s, rfl⟩
  have w886740 : ∀ s, w789560 (G.rep (K₀.ι s)) := fun s => (K₀.range _).1 ⟨s, rfl⟩
  have b := ((H.w047994 n Z₀ Z Φ).1 hΦ).2
  choose f hf using fun s => (K₀.range _).2 (w432169 H G hΦ (w942729 s))
  have r : ∀ s (c : w289150 n Z.M), w091285 c → ∀ y ∈ c.target, G.rep (K₀.ι (f s)) (v037707 Φ c) y = G.rep (K.ι s) c y :=
    fun s c hc y hy => by rw [hf]; exact w967492 H G hΦ _ hc hy
  have fa : ∀ s t, f (s + t) = f s + f t := fun s t => K₀.inj (by
    rw [map_add K₀.ι, hf, hf, hf, map_add K.ι]
    funext x
    simp only [v132842, Pi.add_apply, map_add])
  have fs : ∀ (a : ℂ) s, f (a • s) = a • f s := fun a s => K₀.inj (by
    rw [map_smul K₀.ι, hf, hf, map_smul K.ι]
    funext x
    simp only [v132842, Pi.smul_apply, map_smul])
  obtain ⟨m, c, A, hA, w511153⟩ := v738330 H Z
  obtain ⟨C, hC⟩ := (H.w119529 n V G Z₀ K₀).2.2.2.1 m (fun l => v037707 Φ (c l)) A
    (fun l => ⟨b _ (hA l).1, (hA l).2.1, (hA l).2.2.trans (w775931 Φ (c l)).ge⟩)
    fun x => (w511153 (Φ x)).imp fun l h => ⟨w695147.2 h.1, h.2⟩
  choose D w109557 hD using fun l => (H.w119529 n V G Z K).2.2.1 (c l) (A l) (hA l).1 (hA l).2.1 (hA l).2.2
  have w236842 : ∀ s, ‖f s‖ ≤ Real.sqrt (|C| * ∑ l, D l) * ‖s‖ := fun s => by
    refine w375114 (norm_nonneg s) (fun l => integral_nonneg fun y => sq_nonneg _) w109557 (hC (f s)) fun l => ?_
    refine le_of_eq_of_le (w725020 (c l).open_target (hA l).2.2 fun y hy => ?_) (hD l s).1
    exact congrArg (fun w => ‖w‖ ^ 2) (r s (c l) (hA l).1 y hy)
  refine ⟨LinearMap.mkContinuous ⟨⟨f, fa⟩, fs⟩ _ w236842, fun c hc s y hy => r s c hc y hy, fun u v => ?_⟩
  change K₀.P.Q (f u) (f v) = K.P.Q u v
  have p₀ := (H.w788566 n V G Z₀).1 _ _ (w886740 (f u)) (w886740 (f v))
  have p := (H.w788566 n V G Z).1 _ _ (w942729 u) (w942729 v)
  have v₀ := K₀.w907786.1
  have v₁ := K.w907786.1
  refine ((H.w655658 n V G Z₀ K₀).2.2.2.2.2.2.2.1 _ _).trans (Eq.trans ?_ ((H.w655658 n V G Z K).2.2.2.2.2.2.2.1 _ _).symm)
  refine w497879 K₀.μ K.μ Φ Φ.continuous (fun l => (c l).source) (fun l => (c l).open_source)
    (fun z => (w511153 z).imp fun l h => h.1) p₀.1 p.1 fun l B hB w734432 => ?_
  refine (p₀.2 _ K₀.w907786 (v037707 Φ (c l)) (b _ (hA l).1) (Φ ⁻¹' B) (fun x hx => w695147.2 (hB hx)) (Φ.continuous.measurable w734432)).trans
    (Eq.trans ?_ (p.2 _ K.w907786 (c l) (hA l).1 B hB w734432).symm)
  rw [w671129]
  refine w725020 (c l).open_target ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (c l).map_source (hB hz)
  · rw [r u _ (hA l).1 y hy, r v _ (hA l).1 y hy]

end w260135

theorem w508044 : v285448 → w440232 := fun H _ _ _ _ _ G _ K _ K₀ Φ hΦ => w260135.v044035 H G K₀ K Φ hΦ

end w675311.w776185
