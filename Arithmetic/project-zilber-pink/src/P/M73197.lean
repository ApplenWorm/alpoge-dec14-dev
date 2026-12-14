import P.M63304
import P.M20970
import P.M48103
import P.M42011

set_option autoImplicit false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F Module Matrix Metric Filter Topology MvPolynomial
open w810138 (w478944 w750543 w890648 w300491)
open w228282 (w143928.mono w143928.v873474 v482476)
open w228282.N (w899827 w327066 w292805 v092244 w903852 w584159 w811017 w368519)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem w133661 (x₀ : w037870) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : v811181 p = v811181 z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.w082629.w253539).2
  have u := (x₀.aut B.D).2.2 _ N.w082629.w253539
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem w631636 (h : w676963 x) : w750543 fun t => v811181 (x t) := Sum.rec h.1.1 h.2.1
theorem w231901 (h : w676963 x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem w695105 (h : w676963 x) {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : w750543 fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.w499379 i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem w877251 (x₀ : w037870) (w166225 : w093973) (h : w676963 x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, w676963 x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, w890648 n (fun t => v811181 (x t)) → w890648 n fun t => v811181 (x' t)) ∧
      ∀ l p, w496948 l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ v460018 l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l p := by
  obtain ⟨ρ, r1, r2⟩ := v092244 hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨w903852 h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, w903852 h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (w133661 x₀ (w231901 h t t1) (w231901 h 0 z0) (funext fun i => (w899827 (w631636 h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => v811181 (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := w166225 g r B Unit (ball 0 1) (fun w => x (w ())) {v460018 l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => w327066 (w899827 (w631636 h) i))
      (Set.image_subset_iff.2 fun _ hw => w231901 h _ (w292805.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {v460018 l p})) (by simpa using r2 (x · ∈ v460018 l p) b)⟩
    exact e ⟨fun _ => t, w292805.2 m, rfl⟩
theorem w377439 (a : w481439) (w079641 : w968803) (h : w676963 x) (n : w496948 l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) :
    w890648 (0 + w457948 l (x 0)) fun t => v811181 (x t) := by
  obtain ⟨-, e, -, 𝒬, w087246, w105579⟩ := w079641 g r B l _ n
  rw [← e]
  exact N.w178585 (S := {u | ∃ z ∈ v460018 l (x 0), u = Sum.elim Empty.elim (v811181 z)}) a.G.f.w316334 (w := fun _ => Empty.elim) (·.elim)
    (w631636 h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => w105579 Δ fun P m => u _ (N.w601988 N.w233627 P) (by
      rintro _ ⟨z, w, rfl⟩; exact w087246 P m z w)
theorem w505933 (l1 : w436873) (h : w496948 l p) (h' : w496948 k p) (s : v460018 l p ⊆ v460018 k p) : w457948 l p ≤ w457948 k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem w596890 (h : l ≤ k) : v460018 l p ⊆ v460018 k p := fun _ u => ⟨w228282.w208748 h.1 _ u.1, w208748 h.2 u.2⟩
theorem w531370 (a : w481439) (w419095 : w228282.w642562.w886607 𝔲) (h : w496948 l p) : w496948 (v482476 g 𝔲 ⊔ l.1, l.2) p ∧
    w457948 (v482476 g 𝔲 ⊔ l.1, l.2) p + w228282.w457948 (v482476 g 𝔲 ⊓ l.1) p.1 = w457948 l p + w228282.w457948 (v482476 g 𝔲) p.1 := by
  have nu := (((a.l.w556812 g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 w419095).2.1
  obtain ⟨m1, w066881⟩ := ((a.l.w077218 g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (w228282.N.w182339 a.l 𝔲 h.1.2.1)
  have e : v132842 (v482476 g 𝔲 ⊔ l.1) = v132842 l.1 := le_antisymm ((w868578 ((sup_le_sup_right (w117698 a nu.2.1).1 _).trans
    (w214863 a h.1.2.1).le)).trans (w677354 a)) (w868578 le_sup_right)
  have w894543 := (w401895 a m1).2.1
  have w258653 := (w401895 a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [w796677 a h.1.2.1, w796677 (l := (v482476 g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show w384715 (B := B) (v482476 g 𝔲 ⊔ l.1, l.2) = w384715 l by
    simp only [w384715, v504839, e]]
  rw [e] at w894543
  dsimp only
  omega
theorem w991762 {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (w573381 : v j₀ ≠ 0) (h : w228282.w854883 ⊥ u w) :
    w228282.w854883 ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ w228282.w397363 ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : w228282.w397363 ⊥ u ≤ w228282.w397363 ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ w573381]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : w228282.w397363 ⊥ _))

set_option maxHeartbeats 800000 in
theorem w560375 (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (w079641 : w968803) (w166225 : w093973) (w097175 : w282578) (as : w925510) (al : w809032) : w512508 := fun g =>
    w143928.mono (w143928.v873474 (w143928.v873474 (a.b.w043067 g) (al g)) (w143928.v873474 (as g) (w097175 g)))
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
