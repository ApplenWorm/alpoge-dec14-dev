import P.M68100
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185
open w045111

theorem w647078 (H : w623878) (w074002 : w614078) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {G : w451715 n V} {Z : w990568 n} (K : v827334 G Z) {r : ℕ} {b : Fin r → Completion K.S}
    (hb : K.P.w012146 b) {μ : Z.M → E n →L[ℝ] E n} {Ω : Z.M → ℂ} (w976298 : v256876 (n := n) Ω) (h0 : ∀ x, Ω x ≠ 0)
    (hm : w718061 b (K.w076561 μ) *ᵥ co b (K.top Ω) = 0)
    (loc : ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, v113175 μ c W x ∧ w693941 (w646849 Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, v024928 k φ y = ∑ j, W y j * w646849 Z.g c y j k) :
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, w660551 c → x ∈ c.source → v113175 μ c (w996800 w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, v024928 k (f ∘ c.symm) (c x) = ∑ j, w996800 w c (c x) j * w646849 Z.g c (c x) j k := by
  have w076561 : w645109 μ := fun x => let ⟨c, W, _, _, l, _⟩ := loc x; ⟨c, W, l⟩
  obtain ⟨ac, -, cm, -⟩ := H.K1 n V G Z K μ w076561
  obtain ⟨w323855, -, w320200, -⟩ := H.w774718 n V G Z K Ω w976298
  obtain ⟨-, -, w636913, -, -, -, -, w883187, -, w125775, -⟩ := H.w399263 K.S K.P ((H.w254642 n V G Z).2 K).1 r b hb
  obtain ⟨w133764, -, -, -, -, -, -, -, -, -, w533252, lin, -⟩ := H.w792351 n V G
  obtain ⟨-, -, -, w888094, w416265, w888227, w146857, -⟩ := H.w914779 n V G
  have w136914 := fun w => (w133764 0 w).2.2.2
  generalize K.top Ω = t at w323855 w320200 hm
  have w881372 : ∀ x, K.ι t x = Ω x • G.top := congrFun w323855
  have nb : ∀ {c : w289150 n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} hx =>
    c.open_target.mem_nhds (c.map_source hx)
  have w425014 : ∀ {c : w289150 n Z.M}, w660551 c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι (K.w076561 μ t)) c y = G.w076561 (w225892 μ c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [w139184 K H hc hy _ (ac t), (((H.w033410 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.1 μ).1]
  have ty1 : ∀ x, v780494 n 1 (G.N - G.h) (K.ι (K.w076561 μ t) x) = K.ι (K.w076561 μ t) x ∧
      v780494 n 1 (G.N + G.h) (K.ι (K.w076561 μ t) x) = K.ι (K.w076561 μ t) x := fun x => by
    have : K.ι (K.w076561 μ t) x = Ω x • G.w076561 (μ x) G.top := (ac t x).trans (by rw [w881372]; exact map_smul _ _ _)
    rw [this, map_smul, map_smul, (w146857 _).1, (w146857 _).2.1]
    exact ⟨rfl, rfl⟩
  have w132496 : ∀ x, ∃ (c : w289150 n Z.M) (f : E n → V), w660551 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.w317159 f y = G.rep (K.ι (K.w076561 μ t)) c y := fun x => by
    obtain ⟨c, W, hc, hx, ev⟩ := w076561 x
    refine ⟨c, fun z => G.w136914 (W z) (G.rep (K.ι t) c z), hc, hx, ?_⟩
    filter_upwards [ev, nb hx] with y ⟨w785121, w841399⟩ hy
    refine ⟨w550123 G w136914 w785121 (w942729 K H hc hy t), fun j => ?_, ?_⟩
    · rw [w863139 K H hc hy w323855, map_smul, map_smul, (w888227 _ j).2, smul_zero]
    · rw [w618834 K H hc hy w320200 w785121, w425014 hc hy, w342984 G w841399]
  obtain ⟨s, w352859, bs, ty⟩ := w074002 n V G Z K 1 (K.w076561 μ t)
    ((w883187 _).2.2.1 (((w125775 _ (.tail _ (.tail _ (.head _)))).2.2 _ t cm w320200).trans hm)) ty1 w132496
  have ex : ∀ x, ∃ w : E n, K.ι s x = G.w136914 w (K.ι t x) := fun x => by
    refine ⟨(Ω x)⁻¹ • fun j => G.q G.top (G.a j (K.ι s x)), (w416265 _ (ty x).1 (ty x).2).trans ?_⟩
    rw [w881372, map_smul, w744748 G w136914]
    exact (smul_inv_smul₀ (h0 x) _).symm
  choose w hw using ex
  have w398963 : ∀ {c : w289150 n Z.M}, w660551 c → ∀ {y}, y ∈ c.target →
      G.rep (K.ι s) c y = G.w136914 (w996800 w c y) (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    rw [w139184 K H hc hy (fun x => G.w136914 (w x)) hw, ((H.w033410 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.1 w]
  have w169351 : ∀ {c : w289150 n Z.M}, w660551 c → ∀ {y}, y ∈ c.target → ContDiffAt ℝ ∞ (w996800 w c) y := fun {c} hc {y} hy =>
    contDiffAt_pi.2 fun j => v010477 K H hc hy w323855 h0 (G.a j) s fun z hz => by
      rw [w398963 hc hz, w863139 K H hc hz w323855, map_smul, map_smul, (w888227 _ j).1, smul_comm]
  have w661122 : ∀ {c : w289150 n Z.M}, w660551 c → ∀ {y}, y ∈ c.target →
      v034485 (w225892 μ c y) = v034485 (fderiv ℝ (w996800 w c) y) := fun {c} hc {y} hy => by
    have e : G.w076561 (w225892 μ c y) (G.rep (K.ι t) c y) = G.w076561 (fderiv ℝ (w996800 w c) y) (G.rep (K.ι t) c y) := by
      rw [← w618834 K H hc hy w320200 (w169351 hc hy), ← w425014 hc hy, ← bs, ← w989935 K H hc hy]
      exact w632751 G (Filter.mem_of_superset (c.open_target.mem_nhds hy) fun z hz => w398963 hc hz)
    rw [w863139 K H hc hy w323855, map_smul, map_smul] at e
    have e' := (Ne.isUnit (w810663 H hc hy h0)).smul_left_cancel.1 e
    have := (w146857 (w225892 μ c y - fderiv ℝ (w996800 w c) y)).2.2 (by rw [w809575]; exact sub_eq_zero.2 e')
    rwa [w803831, sub_eq_zero] at this
  have w967804 : K.w140551 K.P.L fun x => G.L (Z.g x) :=
    (H.w655658 n V G Z K).1 _ ((H.w033410 n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  have ι2 : ∀ x, K.ι (I • K.P.L s) x = ∑ k, (∑ j, w x j * Z.g x j k) • G.b k (Ω x • G.top) := fun x => by
    rw [map_smul, ← w141077 G H.w914779, ← w881372, ← hw]
    exact congrArg (I • ·) (w967804 s x)
  have r2 : ∀ {c : w289150 n Z.M}, w660551 c → ∀ {y}, y ∈ c.target → G.rep (K.ι (I • K.P.L s)) c y =
      ∑ k, (∑ j, w996800 w c y j * w646849 Z.g c y j k) • G.b k (G.rep (K.ι t) c y) := fun {c} hc {y} hy => by
    have e : G.rep (K.ι (I • K.P.L s)) c y = I • G.rep (K.ι (K.P.L s)) c y := by
      rw [map_smul]
      exact map_smul (G.Γ _) I _
    rw [e, w139184 K H hc hy _ (w967804 s), ((H.w033410 n V G Z).2.2.1 c hc y hy).2.2.2.1, w398963 hc hy, w863139 K H hc hy w323855, w141077 G H.w914779]
  have H2 : ((I • K.P.L s : K.S) : Completion K.S) ∈ K.P.w712746ᗮ := by
    rw [Completion.coe_smul]
    refine Submodule.smul_mem _ _ ((w883187 _).2.2.1 ?_)
    have := (w636913 K.P.L (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))).2 s
    rw [(w883187 _).2.2.2 w352859, mulVec_zero] at this
    simpa using this
  have w973498 : ∀ x, ∃ (c : w289150 n Z.M) (f : E n → V), w660551 c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧
      (∀ j, G.b' j (f y) = 0) ∧ G.w317159 f y = G.rep (K.ι (I • K.P.L s)) c y := fun x => by
    obtain ⟨c, W, θ, φ, ⟨hc, hx, ev⟩, pt, w607904⟩ := loc x
    unfold w693941 at pt
    refine ⟨c, fun z => (φ z - ∑ j, θ z j * (W z - w996800 w c z) j) • G.rep (K.ι t) c z, hc, hx, ?_⟩
    filter_upwards [ev, nb hx, pt, w607904] with y ⟨w785121, w841399⟩ hy ⟨w093797, w398015⟩ ⟨w848444, w594526⟩
    have w592866 : ContDiffAt ℝ ∞ (fun z => W z - w996800 w c z) y := w785121.sub (w169351 hc hy)
    have du : DifferentiableAt ℂ (fun z => W z - w996800 w c z) y := by
      refine ((H.E8 n V G).2.2 _ y (w592866.differentiableAt (by simp))).1.2 ?_
      have : fderiv ℝ (fun z => W z - w996800 w c z) y = fderiv ℝ W y - fderiv ℝ (w996800 w c) y :=
        ((w785121.differentiableAt (by simp)).hasFDerivAt.sub ((w169351 hc hy).differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [this, w803831, ← w841399, ← w661122 hc hy, sub_self]
    have w151122 : ContDiffAt ℝ ∞ (fun z => φ z - ∑ j, θ z j * (W z - w996800 w c z) j) y :=
      w848444.sub (ContDiffAt.sum fun j _ => (contDiffAt_pi.1 w093797 j).mul (contDiffAt_pi.1 w592866 j))
    refine ⟨w151122.smul (w942729 K H hc hy t), fun j => ?_, (w647055 K H hc hy w320200 w151122).trans ?_⟩
    · rw [w863139 K H hc hy w323855, map_smul, map_smul, (w533252 j).2, smul_zero, smul_zero]
    rw [r2 hc hy]
    refine Finset.sum_congr rfl fun k _ => congrArg (· • _) ?_
    refine (w779367 (w848444.differentiableAt (by simp)) (w093797.differentiableAt (by simp)) du k).trans ?_
    rw [w594526, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(w398015 j k).1, Pi.sub_apply]
    ring
  obtain ⟨s₂, -, bs₂, ty₂⟩ := w074002 n V G Z K 0 _ H2 (fun x => by rw [ι2]; exact w451439 G H.A1 H.w792351 H.w914779 _ _) w973498
  have ex : ∀ x, ∃ a : ℂ, K.ι s₂ x = a • K.ι t x := fun x => by
    obtain ⟨a, ha⟩ := lin _ fun j => ⟨(w888094 _).1 (ty₂ x).2 j, (ty₂ x).1 j⟩
    exact ⟨a * (Ω x)⁻¹, by rw [ha, w881372, mul_smul, inv_smul_smul₀ (h0 x)]⟩
  choose f hf using ex
  have w785338 : ∀ c : w289150 n Z.M, G.rep (K.ι s₂) c = fun z => (f ∘ c.symm) z • G.rep (K.ι t) c z := fun c => funext fun z => by
    unfold w451715.rep
    rw [hf, map_smul]
    rfl
  refine ⟨w, f, fun c x hc hx => ?_⟩
  have hy := c.map_source hx
  have sf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) := v010477 K H hc hy w323855 h0 1 s₂ fun z _ => congrFun (w785338 c) z
  refine ⟨⟨hc, hx, (nb hx).mono fun y hy => ⟨w169351 hc hy, w661122 hc hy⟩⟩, sf, fun k => ?_⟩
  have e := w989935 K H hc hy s₂
  rw [w785338, w647055 K H hc hy w320200 sf, bs₂, r2 hc hy, w863139 K H hc hy w323855] at e
  exact v777704 G H.w792351 (u := fun k => v024928 k (f ∘ c.symm) (c x)) (v := fun k => ∑ j, w996800 w c (c x) j * w646849 Z.g c (c x) j k)
    (w810663 H hc hy h0) e k

theorem w300386 : w623878 → w614078 → w162955 := fun H w074002 _ _ _ _ _ _ _ K _ _ hb _ _ w976298 h0 hm loc =>
  w647078 H w074002 K hb w976298 h0 (by rw [hm, zero_mulVec]) loc

end w675311.w776185
