import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem w877237 (G : w486896) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.v827334 X θ 𝒯)
    {T : ℂ → A} (w915672 : w750543 fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.w989219 X (F.w357546 θ) W ∧ T 0 ∈ W ∧ (∀ V, F.v556251 X (F.w357546 θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        w890648 (F.dim X (F.w357546 θ) W) fun t => F.v343061 θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨w456038, w475049⟩ := G.f.w227671 _ _ _ θ 𝒯 m
  have hW := w456038 (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (w690205 w915672 P).eq_zero_or_eq_zero_of_mul_eq_zero (w690205 w915672 P') h (convex_ball _ _).isPreconnected)
  have w247127 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.w357546 θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, w247127 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.w294458 _ _ ((w475049 i₀).1 _ hW ⟨_, w247127 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.w602140 _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, w247127 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨w247127 t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem w889782 (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : w300491 (g + r)} (a1 : w496948 𝔩 p) :
    ∃ 𝔥, w668408 𝔥 p ∧ v482476 g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ w457948 𝔥 p + w457948 (𝔩 ⊓ w240665 𝔲 p) p ≤ w457948 𝔩 p + w457948 (w240665 𝔲 p) p := by
  obtain ⟨m1, w066881, -⟩ := ((l.w556812 g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have w894543 := ((l.w077218 g r _ _ a1).2.2.2.1 _ (m1.w831843 l)).1
  have w258653 := fun 𝔨 (h : w496948 𝔨 p) => ((l.w077218 g r _ _ w066881).2.2.2.1 _ h).2.2.2.2 (w182339 l 𝔲 h.2.1)
  obtain ⟨w743280, w399601⟩ := w258653 _ a1
  obtain ⟨w605206, w844132⟩ := ((l.w077218 g r _ _ w743280).2.2.2.1 _ (m1.w831843 l)).2.2.2.2 (sup_le
    ((((l.w556812 g r).2.2 _ a1.1).2.2.2.1 _ w743280.2.1).1 w743280) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (w258653 _ w894543).2
  have w570428 := w177861 (inf_le_inf_left (v482476 g 𝔲) (inf_le_left (a := 𝔩) (b := w240665 𝔲 p))) p
  have w074350 := w177861 (show v482476 g 𝔲 ⊔ 𝔩 ⊓ w240665 𝔲 p ≤ (v482476 g 𝔲 ⊔ 𝔩) ⊓ w240665 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right w605206.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem w877251 (l : w326116) {T₁ : ℂ → w300491 (g + r)} (h : w481202 T₁) {P : w300491 (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → w300491 (g + r), w481202 T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, w890648 a (w536605 T₁) → w890648 a (w536605 T)) ∧ ∀ 𝔩 p, w496948 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ v460018 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ v460018 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := v092244 hP
  refine ⟨fun t => T₁ (ρ * t), ⟨w903852 h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      w250333 l h a (r2 (T₁ · ∈ v460018 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((w377637 h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem w584159 {κ : Type} {f : ℂ → κ → ℂ} (h : w750543 f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (w899827 h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem w804447 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (a : w350316) : w704043 := fun g =>
    w143928.mono (w143928.v873474 (w143928.v873474 (b.w043067 g) (b.w817102 g)) (a.w321474 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO w512847 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.w860498 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.v164908 hO.1)
  have c1 := w356429 b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := w877251 l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ v454453 D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, v454453 Z.β (co M p) i ≠ 0 ∧ v454453 Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((w584159 c1 hc).and (w584159 (w811017 c1 D.α) hi)).and
      ((eventually_all.2 fun i => (w584159 (w811017 c1 Z.β) (hO.2 i).1).and (w584159 (w811017 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) w512847))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := w356429 b hT M
  have w915672 : w750543 fun t => D.θ (T t) := w811017 c2 D.α
  obtain ⟨W, w247127, w187560, w850106, w392929⟩ := w877237 G (θ := D.θ) D.model w915672 fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have w905775 : w750543 fun t => F.v343061 D.θ i₀ (T t) := fun i => (w915672 i).fun_div (w915672 i₀) fun t h => (h1 t h).1.2
  have w383179 : w750543 fun t => F.v343061 (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have w705478 := (G.f.w611068 _ _ _ _ _ w905775 w383179 w392929).2 fun j => w212789 k w905775 (f := fun t => F.v343061 (co M) (none, c₀) (T t) j)
    (fun _ => w383179 j) fun t ht => w309104 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.w404797 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have w531508 := a3 (0 + w457948 𝔩 (T 0)) _ (w988986 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => w436666 l h a1 a2) w705478
  have w560602 := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) w705478
  obtain ⟨𝔥, n1, w570428, w074350, w809400⟩ := w889782 l D.symm a1
  have w888237 := (ha r 𝔲 D).2 _ _ n1 w570428
  have w539055 := v974137.w090634 l (ha r 𝔲 D) a1.1
  have w892391 : D.w060384 _ := ⟨_, _, n1, w570428, rfl⟩
  refine ⟨W, w247127, w187560, w850106 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.w522308 G (((ha r 𝔲 D).1.least τ
    (w368519 w247127.1 hτ)).2 ⟨w892391, w850106 _ ((ha r 𝔲 D).1.sub _ w892391).1.1 (fun t h => w884074 _ (w208748 w074350 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [v974137.w293545, v974137.w357546] at w888237 w539055 ⊢
  omega
end w228282
