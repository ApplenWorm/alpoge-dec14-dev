import P.M03690

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w239122 {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem w861529 (w747348 : w971503) (M : ℕ) (k : w247873 g r M) : ContinuousOn (fun T => co M T k) (w982834 g r) :=
  fun T h => (((w747348 g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem w754098 (w303567 : F.w513889) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.w340002}) : F.w174506 θ F.w340002 W :=
  (w303567 _ _ W θ).2 F.w340002 W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.w340002} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem w138430 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.v807956 X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.v343061 θ c₀ b) P = 0 → eval (F.v343061 θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, w701656 K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, w087246, w105579, w358612⟩ := w475112 o c₀
  exact (mul_eq_zero.1 ((w358612 _ ha).symm.trans (h.2 _ ⟨n, Q, w087246, w105579, rfl⟩
    ((w358612 _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem w693976 {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.v807956 X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.v343061 θ c₀ a) P).symm.trans
    ((w138430 h ha).2 _ (w807427 o j) ((eval_rename j (F.v343061 θ c₀ b) P).trans e))
theorem w447211 {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, w087246, -, w358612⟩ := w475112 (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul w087246, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, w358612 x h]

variable (G : w486896) (l : w326116) (k : w582045) (w747348 : w971503) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
include l w747348 in
theorem w255389 (w841755 : w521616 g r M 𝒯) {𝔥 : Lie (g + r)} {T : w300491 (g + r)} (n : w496948 𝔥 T) {c₀ : w247873 g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : w457948 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → w247873 g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.v343061 (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.v343061 (co M) c₀ '' {x ∈ v460018 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.w447628 g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ v460018 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have w464246 : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    w341602 w747348 (fun i j => h.w464246 i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((w464246 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, w873201, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have w309973 : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.v343061 (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((w464246 w (hρ w a).1 i).div (w464246 w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, w873201, by rw [e0], fun w a => (w309973 w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.w464246 i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (w309973 0 (Metric.mem_ball_self w873201)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((w747348 g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine w841755.w729444 T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.v343061, Pi.zero_apply]
    ring

include G l k w747348 in
theorem w131579 (w841755 : w701186) (w627172 : w214664) (w481204 : w775030) : w473844 := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := w841755 g r M c 𝒯 hg
  have r1 : ∀ x ∈ v460018 𝔥 T, v857391 F.w340002 (co M x) ≤ w457948 𝔥 T := fun x hx => by
    have hm := G.f.w505413 g M 𝒯 hg.w441847
    have hs := G.w684822 g M 𝒯 hg.w441847 hg.w670872
    have n0 := hm.ne (v918804 x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.w508321 _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.w340002 inferInstance (v918804 x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.w340002 _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.w913482 _ _ _ _ _ _ _ _ _ hm hs).2.1 F.w340002 inferInstance (v918804 x) hx.1.2).1).trans
          ((G.f.w777933 g M 𝒯 hg.w441847).2.2 (v918804 x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.w340002 _ _ n0 (w875545 b hx.1)).2.1
    have w694113 := w627172 g r M c 𝒯 hg x hx.1
    have w033666 := w177861 ((a.w784722.1 hx).w731507 l) x
    have w574061 := a.w796677 l (a.w784722.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.w447628 g r 𝔥 T (a.w831843 l)
  obtain ⟨op, w321856, z, -, im⟩ := h.op
  have w464246 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    w239122 (w341602 w747348 (fun i j => h.w464246 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (w247873 g r M) F.w340002) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.w966324 _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.w340002.subtype Q)) op
    (w321856.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact w464246 _)
  have m₀ : Φ w₀ ∈ v460018 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : v460018 𝔥 T ⊆ F.v807956 (w982834 g r) (co M) F.w340002 (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := v109832.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := w875545 b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, w754098 G.f.w177008 (fun i => (w861529 w747348 M i).mono fun _ h => h.1)
    (fun x h => w875545 b h.1) fun x h => a.w898133 (a.w784722.1 h) ▸ w481204 g r M c 𝒯 hg 𝔥 x (a.w784722.1 h),
    fun x ⟨⟨U, hU, xU⟩, w296434⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (w875545 b a.1)
    obtain ⟨Ψ, ρ, w873201, -, d, inj, mem⟩ := w255389 l w747348 b (a.w831843 l) hc rfl
    obtain ⟨j, hj⟩ := G.f.w619946 _ _ Ψ ρ w873201 d inj
    refine ((k.hRK _ _ F.w340002 _ _ x0 x0).1 c₀ (w138430 (sub (w529582 _ a.1)) hc).1 _).2
      ⟨j, w390991.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact w693976 (sub hy.1) hy.2 j o e
  choose cc hcc using w296434
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.v343061 (co M) c₀ '' {y ∈ v460018 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ v460018 𝔥 T, co M y c₀ ≠ 0 → eval (F.v343061 (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have w954871 : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, w087246, w105579⟩ := w447211 P c₀
    (w105579 x).1 (hx n Q w087246 fun y a => (w105579 _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using w954871 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := w447211 P c₀
    obtain ⟨n', Q', -, q'⟩ := w447211 P' c₀
    refine ((G.f.w432830 _ D _ op w321856 (w464246 Q).differentiableOn).2 _ (w464246 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : w247873 g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.w575371 _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (w457948 𝔥 T) A pr rfl
    (w138032 pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((w138430 (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.w340002 _ _ x0 x0).1 c₀ c0 _).2 ⟨j, w390991.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.v343061 (co M) c₀ y) P).trans (w693976 (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, w513889⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, w624511⟩ := b.proper K w513889 fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ w059429 (w457624 g r M) (v460018 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := w624511 p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, w410163⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (w303234 G l (w822929 l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.v343061, w909157 ⟨s, s0, w410163⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun w410163 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have w525304 := fun i => (w861529 w747348 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (w525304 i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (w525304 c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => w875545 b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.w269173 g r).2.2 _ 𝔥 T (fun γ => w822929 l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, w410163⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun w410163 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.v343061, ← w909157 ⟨s, s0, w410163⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := w255389 l w747348 b ((a.w784722.1 hy.1).w831843 l) hy.2 (a.w796677 l (a.w784722.1 hy.1))
      rwa [a.w898133 (a.w784722.1 hy.1)] at this)
    _ w954871 ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem w870592 : ∃ (𝔭 : Lie (g + r)) (T : w300491 (g + r)), w668408 𝔭 T ∧ v460018 𝔭 T = w982834 g r ∧ ∀ A, w155687 A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.w556812 g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.w079153 g).2.2.2
  have m := ((l.w176739 g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem w464948 (w841755 : w701186) (cl : w473844) : v824674 := by
  intro g r M c 𝒯 hg
  classical
  have b := w841755 g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := w870592 G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : w247873 g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → w932892 𝒯 x, fun x h => w875545 b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end w228282.C
