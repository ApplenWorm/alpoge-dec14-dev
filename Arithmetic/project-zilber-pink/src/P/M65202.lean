import P.M13139
import P.M07358

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273
open w581521 w581521.L w175273.L w892357 w810138.F Module Matrix Metric Filter Topology
open w810138 (w478944)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem _root_.w740358.w084031 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (w318025 : w262357) (w914363 : w740358.w918180 w568087) (al : w740358.w809032 w568087) : w740358.w294480 w568087 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, w496948 l x →
    w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) ∧ dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) = w457948 l x := fun g =>
  w056784.w054713.mono (w056784.w054713.v873474 (w056784.w054713.v873474 (w914363 g) (al g)) (lb.w248965 g)) fun M _ ⟨⟨w914363, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : v556251 (B.X r) (w357546 (w228768 𝒟.θ θ)) = v556251 (B.X r) (w357546 (w228768 (w228282.co M) θ)) := funext fun W => propext
      ((((w914363 r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := w228282.N.w368519 c u
        obtain ⟨v1, v2⟩ := (w251867 a w318025 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.w556812 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [w228282.w821985] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [w228282.v394629]) v2]))
    have e1 : w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) = w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) := by unfold w810138.F.w989219; rw [e]
    have e2 : dim (B.X r) (w357546 (w228768 𝒟.θ θ)) = dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) := by unfold w810138.F.dim w810138.F.v043199; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (w163321 a _)
end w175273
end
noncomputable section
namespace w175273
open w581521 w581521.L w175273.L w892357 w810138.F Module Matrix Metric Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem _root_.w740358.w323873 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (x₀ : w037870) (w318025 : w262357) (w749342 : w432984) (l1 : w436873) (w285968 : w291254) (w914363 : w740358.w918180 w568087) (w097175 : w740358.w282578 w568087) (al : w740358.w809032 w568087) : w740358.w955022 w568087 := by
  intro g
  refine w056784.w054713.mono (w056784.w054713.v873474 (w056784.w054713.v873474 (w056784.w054713.v873474 (w914363 g) (al g)) (w056784.w054713.v873474 (w097175 g) (w740358.w084031 lb a w318025 w914363 al g)))
    (w056784.w054713.v873474 (lb.good g) (lb.as g))) ?_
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
end
