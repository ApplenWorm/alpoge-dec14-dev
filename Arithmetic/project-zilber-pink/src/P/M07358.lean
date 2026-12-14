import P.M83979

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w581521.L w175273.L w892357 w810138.F Module Matrix Metric Filter Topology
open w228282 (w143928.mono w143928.v873474)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}

open w228282 w810138 Complex in
theorem w225547 (a : w481439) (hu : w642562.w886607 𝔲) {𝔥 : w810138.Lie (g + r)} {T₀ : w300491 (g + r)} (h : w228282.w496948 𝔥 T₀) : w228282.w496948 (v482476 g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ w228282.v460018 (v482476 g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ w228282.v460018 𝔥 T₀, T ∈ w228282.v460018 (v482476 g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.w057649 g r
  have nm := w182339 l 𝔲 h.2.1
  refine ⟨(((l.w077218 g r _ _ (((l.w556812 g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨w643958, e⟩ : ∃ w643958 : w810138.Lie (g + r), w643958.toSubmodule = (v482476 g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((v482476 g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : v482476 g 𝔲 ⊔ 𝔥 ≤ w643958 := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, w223984, Y', y2, w501625⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := w228282.v015092 (v482476 g 𝔲) ⊔ w228282.v015092 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show w228282.toC (a + b) = w228282.toC a + w228282.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (w819045 l1 w.2))
  have z : ∀ t (S S' : w599178 r ℂ), v602622 0 0 (0 : w772616 g r ℂ) S + t • v602622 0 0 (0 : w772616 g r ℂ) S' = v602622 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : v602622 0 0 (0 : w772616 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, w747348, rfl⟩ : ∃ S : w599178 r ℂ, S.IsSymm ∧ Y = v602622 0 0 0 S := by
    clear w501625
    induction w223984 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
        simp [w228282.toC, v602622, w683382]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (l.w176739 g r).2.1 _ hT.2 (w340883 T) _ (((l.w176739 g r).1 T hT).2.1.add (w747348.smul (I / 2)))
  have w383179 := (l.w751528 g r _ c1).2.2.1
  rw [c2, w915672, w905775, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at w383179
  have w550517 := w383179.trans (Eq.trans (by simp [v918804]) ((congrArg (· + (-1 : ℂ) • v602622 0 0 0 S) (l.w751528 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [w550517, add_sub_right_comm, ← w501625]; simpa using y2⟩, hT, by rw [w550517]; simpa using w223984⟩

theorem w387315 (x : B.P r) : B.v687841 x ∘ (B.e ∘ .inr) = x.2 := funext fun i => w682564 i
theorem w441257 {𝔩 : w810138.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ v460018 (𝔩, w601501 (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ w228282.v460018 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.v687841 z - B.v687841 x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← w387315 z, ← w387315 x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨w105584 ⟨w.1, u ▸ h.2⟩, w954870.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := w954870.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (w058938.le this)

theorem w323873 (a : w481439) (x₀ : w037870) (w318025 : w262357) (w749342 : w432984) (l1 : w436873) (w285968 : w291254) (w914363 : w918180) (w097175 : w282578) (al : w809032) : w955022 := by
  intro g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (w143928.v873474 (w914363 g) (al g)) (w143928.v873474 (w097175 g) (w084031 a w318025 w914363 al g)))
    (w143928.v873474 (a.b.w043067 g) (a.a.w321474 g))) ?_
  rintro M M0 ⟨⟨⟨w914363, al⟩, w097175, a0⟩, ⟨c, w942810, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ w119351 w887069 T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨w763775, m₀⟩, w914363, -⟩ := w914363 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (w097175 r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => w887069 ?_
  have hp := w228282.N.w368519 hV w119351
  obtain ⟨c₀, hc⟩ := ((a.b.w860498 g r M c w942810 hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, w080042, w773159⟩ := w228282.N.w877251 a.l hT₁ (P := fun Z => w228282.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((w228282.N.w584159 (w228282.N.w356429 a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact w228282.w529582 _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, w247127, -, w850106, w392929⟩ := w228282.N.w877237 a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (w228282.N.w356429 a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have w560602 := a3 1 _ (w080042 _ h2) fun j => (w392929 fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [v343061, w228768, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 w560602
  have w535036 : B.E.w496948 (w601501 (B.e ∘ .inr) ⊥) (B.v687841 (T₁ 0, y)) := (w075962 B.w938532).w831843 (w105584 hp) (by rw [w387315]; exact w536226 hp.2)
  have n : w496948 (B := B) (𝔩, w601501 (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, w535036⟩
  have w531508 := (w285968 g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : w508236 B.D.n)) (funext fun i => (w682564 i).symm))).2
  rw [w664912] at w531508
  obtain ⟨w617143, w020316⟩ := a0 _ _ n
  have w638097 : W = w059429 M (v460018 (B := B) (𝔩, w601501 (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.w398042 _ _ _ (a.G.f.w602140 _ _ _ _ _ m₀).1).2.2.2.2 W w247127).2 _ w617143
      ((w850106 _ w617143.1 fun t h => w884074 ((w441257 hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at w531508
    omega
  have w220070 := w638097.ge.trans (w850106 V (((w914363 ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := w225547 a 𝒟.symm a1
  have n' : w496948 (B := B) (w228282.v482476 g 𝔲 ⊔ 𝔩, w601501 (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, w535036⟩
  obtain ⟨w087246, w105579⟩ := al _ _ n' le_sup_left
  obtain ⟨w456038, w475049, w303567, w824431⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, w780697, w991243, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, w087246, w884074 w456038, fun z hz => ?_, not_lt.1 fun lt => t2 (w773159 _ _ w780697.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have w922789 := w228282.N.w368519 w087246.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (w441257 hp).1 v
    obtain ⟨Z, v3, w490815⟩ := s2 _ v1
    have w512847 : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact w228282.N.w418514 hV (w220070 (w884074 ((w441257 (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) w922789
      ((sep _ w512847 z w922789).2 ⟨γ, i, δ, d, z₁, (w251867 a w318025 𝒟.symm w512847).2 ⟨w490815, v2⟩, e⟩)
  · refine ((w824431 _ w780697).2.2.2.2 ?_ ((w441257 (z := (T t, y)) hp).2 ⟨w228282.w208748 le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((w228282.v482476 g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), w991243]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, w066881⟩ := w031880 w749342 l1 𝒟.symm (w228282.w822929 a.l i) (w912113 x₀.lv _ h3 d) (w475049 v)
    have w223984 := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have w501625 := (w303567 z₁ v).2.2.2 𝔲 le_sup_left
    have w822701 := (((((l1 g r B).2 _ _).2 (w824431 _ (nm _ hp)).1).2.2.2 _ w780697).2.2.1)
    rw [inf_eq_right.2 (show ((w228282.v482476 g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), w991243] at w822701
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ w223984 y2 w066881 w501625 w822701 w105579
end w175273
