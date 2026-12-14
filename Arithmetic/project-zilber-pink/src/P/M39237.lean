import P.M13139
import P.M73197

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F Module Matrix Metric Filter Topology MvPolynomial
open w810138 (w478944 w750543 w890648 w300491)
open w228282 (v482476)
open w228282.N (w899827 w327066 w292805 v092244 w903852 w584159 w811017 w368519)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.w740358.w560375 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (w079641 : w968803) (w166225 : w093973) (w097175 : w740358.w282578 w568087) (as : w740358.w925510 w568087) (al : w740358.w809032 w568087) : w740358.w512508 w568087 := fun g =>
    w056784.w054713.mono (w056784.w054713.v873474 (w056784.w054713.v873474 (lb.good g) (al g)) (w056784.w054713.v873474 (as g) (w097175 g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, w097175⟩ r 𝔲 D h3 B κ _ θ w942810 hb V Z x₁ hV hx hO w512847 hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.w860498 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.v164908 hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := w097175 r 𝔲 D h3 B κ θ w942810 hb
  replace al := al r 𝔲 D h3 B κ θ w942810 hb
  have c1 := w228282.N.w356429 a.b hx.1 M
  obtain ⟨x, hT, e0, h1, w977972, h4⟩ := w877251 x₀ w166225 hx (P := fun p => ((w228282.co M p.1 (none, c₀) ≠ 0 ∧ w228282.v454453 D.α (w228282.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, w228282.v454453 Z.β (w228282.co M p.1) i ≠ 0 ∧ w228282.v454453 Z.β' (w228282.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((w584159 c1 hc).and (w584159 (w811017 c1 D.α) hi)).and (w584159 (w695105 hx hb) hj)).and
      ((eventually_all.2 fun i => (w584159 (w811017 c1 Z.β) (hO.2 i).1).and (w584159 (w811017 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) w512847)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, w228768 (w228282.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ w228768 D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ w942810 hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := w228282.N.w356429 a.b hT.1 M
  have w915672 : w750543 fun t => w228768 D.θ θ (x t) := fun i => (w811017 c2 D.α i.1).fun_mul (w695105 hT hb i.2)
  replace c2 : w750543 fun t => w228768 (w228282.co M) θ (x t) := fun i => (c2 i.1).fun_mul (w695105 hT hb i.2)
  obtain ⟨W, w247127, w187560, w850106, w392929⟩ := w228282.N.w877237 a.G m w915672 fun t h => ⟨w231901 hT t h, (n0 t h).2⟩
  have w905775 : w750543 fun t => v343061 (w228768 D.θ θ) (i₀, j₀) (x t) := fun i => (w915672 i).fun_div (w915672 _) fun t h => (n0 t h).2
  have w383179 : w750543 fun t => v343061 (w228768 (w228282.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have w705478 := (a.G.f.w611068 _ _ _ _ _ w905775 w383179 w392929).2 fun j => w228282.N.w212789 a.k w905775 (f := fun t => v343061 (w228768 (w228282.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => w383179 j) fun t ht => w228282.N.w309104 (x := w228768 D.θ θ (x t)) (n0 t ht).2 (w991762 (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.w404797 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have w531508 := a3 _ _ (w377439 a w079641 hT a1 a2) w705478
  have w560602 := a3 _ _ (w977972 _ (hr l a1 (h4 _ _ a1 a2))) w705478
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have w398810 := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := w368519 w247127.1 w187560
  obtain ⟨n1, w570428⟩ := w531370 a D.symm a1
  obtain ⟨w074350, w809400⟩ := w531370 a D.symm (w718281 a a1 (nm _ m0)).1
  have w888237 := w505933 l1 w074350 (w718281 a n1 (nm _ m0)).1 (w596890 ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have w539055 := w228282.w177861 (inf_le_inf_left (v482476 g 𝔲) (inf_le_left (a := l) (b := w240665 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, w247127, w187560, w850106 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := w850106 _ (al _ _ n1 le_sup_left).1.1 (fun t h => w884074 (w596890 (l := l) (k := (v482476 g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have w892391 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have w533896 := (w031880 w749342 l1 D.symm (w228282.w822929 a.l u) (w912113 x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have w211120 := w398810 τ (w368519 w247127.1 hτ)
  have w002111 := w398810 _ m0
  rw [← show τ = v481252 γ δ z from e] at w533896
  simp only [v657442]
  omega
end w175273.J
end
