import P.M98473
import P.M15673
import P.M81363
import P.M58197
import P.M19784
import P.M16547
import P.M50568
import P.M76796
import P.M28067

set_option autoImplicit false
noncomputable section
namespace w175273.G
open Matrix MvPolynomial Filter Topology Metric w581521 w175273.A w892357
open w810138.w468798 (sym w074208 w073487)
open w228282.w468798 (w370598 w719675)
open w810138.F (v343061 w357546)

theorem w697820 {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, w073487 D a (v343061 θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : w073487 D a (w719675 θ c 𝒰 · o) := by
  have e : ∀ x, eval (v343061 θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [v343061, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := v783488.w544599 _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, w719675, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : w892357 g} (G : w551701 B r L M)
theorem w296547 {v} (h : v ∈ G.w281695.X) : G.v749107 v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem w288924 {z} (h : z ∈ B.X r) : ∃ v ∈ G.w281695.X, G.v749107 v = z :=
  have e := w810138.w468798.w809892 h.1.1
  ⟨Sum.elim (w074208 z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ w228282.w982834 g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem w619472 {v} (h : v ∈ G.w281695.X) : AnalyticAt ℂ (fun v => v811181 (G.v749107 v)) v :=
  w188305 (.pi fun p => w810138.w468798.w339855 (w128548 _ v) p.1 p.2) (w160093 (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (w473129 n) := Units.val_injective.countable

theorem w103319 (a : w481439) (x : w037870) (j : w961230) (w749342 : w432984) (w166225 : w093973) {c w085098} (w113447 : w228282.w767388 g M c w085098) (G : w551701 B r M M) {κ : Type} [Fintype κ]
    {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯 w942810} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (w872913 : Θ = w228768 (w228282.co M) θ) (w097175 : w810138.F.v827334 (B.X r) Θ w942810)
    {W W' c₀ l y} (hW : w810138.F.w989219 (B.X r) (w357546 Θ) W) (hW' : w810138.F.v556251 (B.X r) (w357546 Θ) W') (w131407 : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (w831843 : w496948 l y) (w511153 : W ⊆ w059429 M (v460018 l y)) : ∃ l' y', w496948 l' y' ∧ w457948 l' y' = w457948 l y ∧
      v460018 l' y' ⊆ w059429 M (v460018 l y) ∧ ∃ (i : Fin (w810138.F.dim (B.X r) (w357546 Θ) W) → _) (s : (Fin (w810138.F.dim (B.X r) (w357546 Θ) W) → ℂ) → v783488.w541248 G.w281695),
      AnalyticAt ℂ s 0 ∧ G.v749107 (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.w281695.X ∧ G.v749107 (s τ) ∈ W ∩ v460018 l' y') ∧
        ∀ k, v343061 Θ c₀ (G.v749107 (s τ)) (i k) = v343061 Θ c₀ (G.v749107 (s 0)) (i k) + τ k := by
  obtain ⟨w223984, hy1, ny⟩ := Set.not_subset.1 w131407
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (w872913 ▸ h0 w223984 x1 ny :)
  obtain ⟨w044363, s0, s1⟩ := w228282.w468798.w052698 ((a.b.w860498 g r M c _ w113447).off _ x1.1)
  obtain ⟨T, hT, w029693, s2, w624511, w886459⟩ := v783488.v928440 hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨w517565, w528381, hx₁⟩, mu, z₁⟩ := (w228282.w468798.w274742 a.G.f.w586532 a.l.w051665 a.l.w176739 a.l.w751528 a.l.w556812 j.w345179 a.b.w860498 a.b.w686387 w228282.w468798.P.w666817
    w228282.w468798.w946970 a.w382937 g r M c _ w113447).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, w418446, w193074, w583643, h₁, h₂⟩ := w010760 G.c M
  obtain ⟨U₂, w986421, w123701, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ w418446 w193074 h₁ h₂ w583643 κ θ 𝒯 hM hB T hT w029693 s2 _ w624511
  have w802905 : ∀ z, z ∈ w370598 (B.X r) Θ (w044363 ×ˢ w029693) ↔ z.1 ∈ w370598 (w228282.w982834 g r) (w228282.co M) w044363 ∧ z.2 ∈ w370598 B.D.X θ w029693 := fun z => by
    simp only [w370598, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, w872913, w228768, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, w624511⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, w538570, hx, P₀, -, hP⟩ : ∃ V : v783488.w369767 G.w281695 _, (∀ v, v ∈ V.Ω ↔ v ∈ G.w281695.X ∧ G.v749107 v ∈ w370598 (B.X r) Θ (w044363 ×ˢ w029693)) ∧
      (∀ v, V.x v = Sum.elim (w719675 (w228282.co M) c₀.1 w044363 (G.v749107 v).1) (w719675 θ c₀.2 w029693 (G.v749107 v).2)) ∧ ∃ P, v783488.w067645 V P := by
    obtain ⟨v, m, rfl⟩ := w288924 G x1
    have m1 := w528381.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have w066881 := w123701.ge (show v ∘ .inr ∈ _ from ⟨m.2, w886459⟩)
    exact ⟨v504839 mu w517565 w583643 w986421, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (w123701.le h.2).1⟩, (w802905 _).2 ⟨w528381.le h.1, (w123701.le h.2).2⟩⟩,
      fun h => ⟨w528381.ge ((w802905 _).1 h.2).1, w123701.ge ⟨h.1.2, ((w802905 _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, w066881⟩).elim fun _ q => w148562 mu w517565 w583643 w986421 p q cn ⟨v, m1, w066881⟩⟩
  clear w517565 w528381 hx₁ mu z₁ w986421 w123701 hx₂ cn z₂ U₁ U₂ w583643 h₁ h₂
  have e1 : ∀ v, v343061 Θ c₀ (G.v749107 v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, w872913]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : v783488.w369767 G.w281695 (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (v343061 Θ c₀ (G.v749107 v)), V.isOpen, V.w795163, fun γ c v m =>
    ⟨(V.w050415 γ c v m).1, by simp only [e1, (V.w050415 γ c v m).2]⟩, fun v m => w188305 (V.w464246 v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.w464246 v m) _).mul (analyticAt_pi_iff.1 (V.w464246 v m) _)),
    fun v m => (V.w729444 v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (w258383 .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ w044363 ×ˢ w029693 := Finset.mem_product.2 ⟨(s1 _).2 n0.1, w624511⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.v749107 v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((w538570 v).1 m).2.2 _ m0
  have w390048 : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.v749107 v ∈ W})) → G.v749107 v ∈ W := fun v m h =>
    f2.ge ⟨((w538570 v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.v749107 v) c₀)⁻¹ ^ k * eval (Θ (G.v749107 v)) F := fun v =>
        (w581521.G.w300128 _ _ F).trans ((congrArg (eval · F) (w581521.G.w489201 _ _ _)).trans (w581521.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have w512847 : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.v749107 v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, w669257, hR⟩ := v783488.w857303 a.G.f.w294458 a.G.f.w227671 a.G.f.w602140 v783488.w239128 w097175 hW hW' m0
    ⟨hy1, (w802905 _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, w886459⟩⟩ ny
  generalize w810138.F.dim (B.X r) (w357546 Θ) W = d at i t1 t2 R w669257 hR ⊢
  have w823203 : ∀ o, w073487 {v ∈ V.Ω | G.v749107 v ∈ W} (fun v => v343061 Θ c₀ (G.v749107 v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, v343061 Θ c₀ (G.v749107 v) k = φ v) => (show w073487 {v ∈ V.Ω | G.v749107 v ∈ W} (fun v => v343061 Θ c₀ (G.v749107 v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((w538570 v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst w872913
    rintro ((o | o) | k)
    exacts [w697820 (θ := fun v => w228282.co M (G.v749107 v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((w802905 _).1 ((w538570 v).1 m.1).2).1.2) o,
      w697820 (θ := fun v => θ (G.v749107 v).2) w624511 (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((w802905 _).1 ((w538570 v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨w579066, σ, b⟩ := v783488.w158800 v783488.w067246 v783488.w887767 v783488.w870576 V' w512847 (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := w288924 G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(w538570 v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (w823203 o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := w512847 u
      exact h.2 v ⟨m, w390048 v m u⟩⟩
  obtain ⟨ρ, w873201, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have w747348 := fun w u => (w538570 _).1 (b w u).2.1
  have w583709 := fun w u => w390048 _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : w228282.w457624 g r M × B.D.w499190 M => ((w749342 g r B).1 p.1 (w228282.w822929 a.l p.1.2) p.2 (w912113 x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y w831843
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := w166225 g r B _ (ball w579066 ρ) (fun w => G.v749107 (σ w)) (Set.range fun p : w228282.w457624 g r M × B.D.w499190 M =>
    v481252 p.1.1 p.2.1 '' v460018 l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self w873201⟩)
    (fun w u => (w619472 G (w747348 w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (w747348 w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨w579066, mem_ball_self w873201, mem_of_superset (ball_mem_nhds _ w873201)
      fun w u => (w511153 (w583709 w u)).elim fun γ ⟨c1, δ, c2, z, w915672, w905775⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, w915672, w905775.symm⟩⟩
  obtain ⟨l', c1, -, c2, w915672, -⟩ := tr p
  obtain ⟨w, w247127, w187560⟩ := _root_.mem_closure_iff.1 (w581521.w964983.v715206.w308310 w669257 w579066) _ isOpen_ball (mem_ball_self w873201)
  refine ⟨l', _, c1, w915672, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w w247127).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => w187560 ((congrArg (eval · R) (b w w247127).2.2.2.symm).trans (hR _ ⟨w583709 w w247127, (w747348 w w247127).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds w247127)).mono fun τ u =>
      ⟨⟨(w747348 _ u).1, w583709 _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w w247127).2.2.2 k).symm)⟩⟩
end w175273.G
