import P.M21129
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology Metric Matrix
open scoped ComplexOrder
open w341306

namespace w675311.w776185
namespace w803503
variable {n N d : ℕ} {J : Type} {G : J → w704041 N}

theorem w479638 {P : w704041 N} (h : P.IsHomogeneous d) (a : ℂ) (y : E N) : eval (a • y) P = a ^ d * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w762259 {a : ℂ} (h : a ≠ 0) (x : E N) : w314679 (a • x) = w314679 x := by
  ext i j
  have : w530770 (a • x) (a • x) = a * star a * w530770 x x := by
    simp only [w530770, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [w314679, w314679, of_apply, of_apply, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', mul_mul_mul_comm, mul_div_mul_left _ _ (mul_ne_zero h (star_ne_zero.2 h))]
theorem w115587 (h : ∀ j, (G j).IsHomogeneous d) : IsCompact (w314679 '' v439092 G) := by
  have nz : ∀ x ∈ sphere (0 : E N) 1, x ≠ 0 := fun x m => ne_of_mem_sphere m one_ne_zero
  have e : w314679 '' v439092 G = w314679 '' (sphere 0 1 ∩ ⋂ j, {x | eval x (G j) = 0}) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun x m => ⟨nz x m.1, fun j => Set.mem_iInter.1 m.2 j⟩)
    rintro _ ⟨x, m, rfl⟩
    have a : ((‖x‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 m.1))
    exact ⟨_, ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℂ) m.1), Set.mem_iInter.2 fun j => (w479638 (h j) _ x).trans (mul_eq_zero_of_right _ (m.2 j))⟩, w762259 a x⟩
  rw [e]
  refine ((isCompact_sphere 0 1).inter_right (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)).image_of_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ContinuousOn.div (f := fun x : E N => x i * star (x j)) (g := fun x => w530770 x x) (by fun_prop)
      (continuous_id.star.dotProduct continuous_id).continuousOn fun x m z => nz x m.1 (dotProduct_star_self_eq_zero.1 z))

variable {M : Type} [TopologicalSpace M] {ε : M → w427199 N}
theorem w305471 {c c₀ : w289150 n M} {x : M} (m : x ∈ c.source ∩ c₀.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c₀.source :=
  (c.open_target.eventually_mem (c.map_source m.1)).and ((c.tendsto_symm m.1).eventually (c₀.open_source.mem_nhds m.2))
theorem w248185 (w464246 : v714409) {c c₀ : w289150 n M} {p : E n → E N} (hp : ∀ x ∈ c₀.source, w478944 G ε c₀ p x)
    (h : ∀ x ∈ c.source ∩ c₀.source, DifferentiableAt ℂ (c₀ ∘ c.symm) (c x) ∧ DifferentiableAt ℂ (c ∘ c₀.symm) (c₀ x)) {x : M} (m : x ∈ c.source ∩ c₀.source) :
    w548065 ε c (p ∘ c₀ ∘ c.symm) x := by
  refine ⟨m.1, (w305471 m).mono fun y ⟨t, s⟩ => ?_⟩
  have w962180 := w305471 (c := c) ⟨c.map_target t, s⟩
  rw [c.right_inv t] at w962180
  have a : AnalyticAt ℂ (c₀ ∘ c.symm) y := w464246 n _ _ y (w962180.mono fun z ⟨t, s⟩ => c.right_inv t ▸ (h _ ⟨c.map_target t, s⟩).1)
  obtain ⟨⟨i₁, i₂⟩, -, e, -⟩ := (hp _ s).2.self_of_nhds
  refine ⟨⟨AnalyticAt.comp (f := c₀ ∘ c.symm) i₁ a, fun b w z => ?_⟩, e.trans (congrArg ε (c₀.left_inv s))⟩
  rw [fderiv_comp y (f := c₀ ∘ c.symm) i₁.differentiableAt a.differentiableAt] at z
  refine (i₂ b (fderiv ℂ (c₀ ∘ c.symm) y w) z).imp_right fun z => ?_
  have : (c ∘ c₀.symm) ∘ c₀ ∘ c.symm =ᶠ[𝓝 y] id := w962180.mono fun z ⟨t, s⟩ => (congrArg c (c₀.left_inv s)).trans (c.right_inv t)
  have := DFunLike.congr_fun ((fderiv_comp y (f := c₀ ∘ c.symm) (h _ ⟨c.map_target t, s⟩).2 a.differentiableAt).symm.trans (this.fderiv_eq.trans fderiv_id)) w
  rw [ContinuousLinearMap.comp_apply, z, map_zero] at this
  exact this.symm

variable [ChartedSpace (E n) M] (pt : w736837) {p : M → E n → E N} (hp : ∀ x₀, ∀ x ∈ (chartAt (E n) x₀).source, w478944 G ε (chartAt (E n) x₀) (p x₀) x)
include pt hp
theorem w499379 (w464246 : v714409) (h : ∀ j, (G j).IsHomogeneous d) (c : w289150 n M) : w660551 c ↔ ∀ x ∈ c.source, ∃ q, w478944 G ε c q x := by
  have z {c : w289150 n M} {q : E n → E N} {x : M} (h : w478944 G ε c q x) : w548065 ε c q x := ((pt n N d J M G ε c c q q x).1 h).1
  refine ⟨fun H x m => ?_, fun H x₀ x m => ?_⟩
  · have s := hp x x (mem_chart_source _ x)
    exact ⟨_, ((pt n N d J M G ε c _ _ _ x).2 (w248185 w464246 (hp x) (H x) ⟨m, s.1⟩) (z s)).1 h s⟩
  · obtain ⟨q, hq⟩ := H x m.1
    exact ⟨((pt n N d J M G ε _ _ _ _ x).2 (z hq) (z (hp x₀ x m.2))).2.1.differentiableAt, ((pt n N d J M G ε _ _ _ _ x).2 (z (hp x₀ x m.2)) (z hq)).2.1.differentiableAt⟩
theorem w361798 (fl : w313805) {c : w289150 n M} {q : E n → E N} {x : M} (h : w478944 G ε c q x) : w646849 (fun x => v208596 (p x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] v208596 q := by
  filter_upwards [((pt n N 0 J M G ε c c q q x).1 h).2, h.2, c.open_target.mem_nhds (c.map_source h.1)] with y a b t
  have s := hp _ _ (mem_chart_source _ (c.symm y))
  obtain ⟨-, τ, r, ar, e⟩ := (pt n N 0 J M G ε _ _ _ _ _).2 ((pt n N 0 J M G ε c c q q _).1 a).1 ((pt n N 0 J M G ε _ c _ q _).1 s).1
  rw [c.right_inv t] at τ ar e
  exact ((fl n N q q y b.1).2.2.2.2.2.2.2 (p (c.symm y)) q (chartAt (E n) (c.symm y) ∘ c.symm) r 0 s.2.self_of_nhds.1 τ ar (e.mono fun _ => And.right)).1.symm
end w803503

open w803503 in
theorem w135320 : v714409 → w313805 → w736837 → w170231 → w960306 → w938512 := by
  intro w464246 fl pt ge gc n N k d a b J _ U G F s hs
  have ln : w826602 (G s) (Subtype.val : w314679 '' v439092 (G s) → w427199 N) := ⟨IsEmbedding.subtypeVal, Subtype.range_coe⟩
  have ex (x : w314679 '' v439092 (G s)) : ∃ (c : w289150 n (w314679 '' v439092 (G s))) (p : E n → E N), x ∈ c.source ∧ ∀ x' ∈ c.source, w478944 (G s) Subtype.val c p x' := by
    obtain ⟨z, m, e⟩ := x.2
    obtain ⟨Ω, D, O, l, L, P, w779923, w934220, w232236, -, w652651⟩ := ge n N k d a b J U G F s hs z m
    obtain ⟨w595411, w495851⟩ := w779923.w069986 s w232236 z ⟨m, w934220⟩ w652651
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G Ω D O l L P w779923 ⟨_, w595411⟩
    obtain ⟨c, t, -, h⟩ := h s w232236 (F.form s hs) _ _ ln
    have t' : L z ∈ c.target := t.ge w595411
    have : c.symm (L z) = x := Subtype.ext ((h _ (c.map_target t')).2.1.trans (by rw [c.right_inv t', w495851, e]))
    exact ⟨c, _, this ▸ c.map_target t', fun x' m' => (h x' m').2.2⟩
  choose c p hc hp using ex
  let _ : ChartedSpace (E n) (w314679 '' v439092 (G s)) := ⟨Set.range c, c, hc, Set.mem_range_self⟩
  have := isCompact_iff_compactSpace.1 (w115587 (F.form s hs))
  have H := w499379 pt (p := p) hp w464246 (F.form s hs)
  have H₀ (x : w314679 '' v439092 (G s)) : w660551 (chartAt (E n) x) := (H _).2 fun x' m => ⟨_, hp x x' m⟩
  have L (x : w314679 '' v439092 (G s)) := fl n N (p x) (p x) _ (hp x x (hc x)).2.self_of_nhds.1
  exact ⟨⟨w314679 '' v439092 (G s), H₀, fun x => v208596 (p x) (chartAt (E n) x x), fun x => (L x).2.1, fun x => ⟨c x, w250974 (p x), H₀ x, hc x, by
    filter_upwards [(L x).2.2.1, w361798 pt (p := p) hp fl (hp x x (hc x))] with y u v
    rw [v]
    exact u⟩⟩, Subtype.val, F.form s hs, ln, H, fun _ _ _ _ h => w361798 pt (p := p) hp fl h⟩
end w675311.w776185
