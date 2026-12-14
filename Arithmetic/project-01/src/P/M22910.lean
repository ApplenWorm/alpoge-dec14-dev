import P.M62199
import P.M74258
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace w675311.w776185

namespace w740591
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := w833574 j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem w499379 (G : w451715 n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [w451715.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.w586915]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.w076431 (A t) (w833574 j)) _

theorem v569708 [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : w592678) (w624631 : w241710) {G : w451715 n V} {Z : w990568 n}
    (K : v827334 G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : w289150 n Z.M) (R : E n × B → V),
      IsOpen D ∧ w091285 c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD w942729 xs w600782 w588463 w678882 w355143 using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (w588463 x).contDiffAt ((hD x).mem_nhds h)
  have w305471 : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have w040689 : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (w600782 x))
  have w301269 : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (w255332 (c x) (c x x))).differentiableAt.comp s (w678882 x _ (w600782 x))).congr_of_eventuallyEq
      ((w305471 x _ (w600782 x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (w942729 x) (xs x)).1.trans (congrArg _ (w355143 x _ h)))
  have w484899 : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (w301269 ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((w305471 x y h).mono fun t m => (w355143 x _ m).symm)
    rw [← v804236 (cd x _ h) (w678882 x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, w942729 x, xs x, ((w107538 (cd x _ (w600782 x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((w040689 x).mono (w484899 x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((w624631 n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, w942729 x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [w596958 (cd x _ (w600782 x)) e, (hD x).eventually_mem (w600782 x),
        (continuous_fst.tendsto (c x x, s)).eventually (w040689 x)] with q a b d
      rw [← w355143 x _ b, ← w355143 x _ d, ← w484899 x _ _ d, ← hL] at a
      simpa only [w451715.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end w740591

theorem w934866 : w623878 → w589592 := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' w097175 pl Ω w976298 s hs
  refine (w740591.v569708 H.D2 H.w119529 K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, w600782⟩ := w097175.loc x s hs
  obtain ⟨F, w459039, w367924, w931733⟩ := L.top Ω w976298
  obtain ⟨A1, A2⟩ := H.w105420 n B D φ L.isOpen L.smooth L.holo
  have w942729 := ((H.D1 n Z₀).1 c₀ L.w069869).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, w942729, xs, w600782,
    w459039.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (w367924 q m).smul (w740591.w499379 G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨w595534, w269608⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, w269608⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.w499379 t)).1
  have bs := ((H.w047994 n Z₀ (Z t) (Φ t)).1 (H.w844658 n Z₀ B O Z Φ μ 𝓢 w097175 t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have w747348 : v037707 (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have w583709 : v159054 c₀ (v037707 (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ w942729 (c₀.map_target w595534)).2 _ bs (by
    rw [v037707, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from w595534), w747348, w583709, (pl t).1 _ cs _ _ tg, (H.w774718 n V G (Z t) (K t) (Ω t) (w097175.top Ω w976298 t t.2)).1,
    ((H.w033410 n V G (Z t)).2.2.1 _ (L.w499379 t) _ tg).2.2.2.2.2.2.2.2, w931733 t y m, map_smul] at r1
  exact r1

end w675311.w776185
