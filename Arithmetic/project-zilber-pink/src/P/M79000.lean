import P.M97802
import P.M68637
import P.M65828

set_option autoImplicit false
noncomputable section
namespace w175273.G
open Matrix MvPolynomial Filter Topology Metric w581521 w175273.A w892357
open w810138.F (v343061 w357546 v556251 w989219)
open w228282 (w143928.mono w143928.v873474)
open w581521.G (w902835 hom w489201 w007236)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w480027 (w656176 : w581521.G.w366161) {D : w063846} {M : ℕ} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (w894543 : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : v783488.w122178 D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      w151962 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => v343061 θ c₀ (c.pt v)) (fun v => D.v132842 (c.pt v)) (D.v132842 D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, w946805, a, B, g1, g2, w731638, w969539, w120277⟩ := w656176 D M κ θ 𝒯 m0 w894543 b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, w731638, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((w007236 (γ := fun v => θ (c.pt v)) (fun i => w731638 i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => w902835 θ c₀ h (c.pt v), H, w946805, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := w120277 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, w223984, y2, w501625⟩ := w969539 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y w223984).2.1] at y2 w501625
    exact ⟨_, ⟨(c.bij.2 y w223984).1, y2⟩, w501625⟩
  obtain ⟨x0, x1, w838305, w862646, w023185, w330657⟩ := w120277 v u.1 u.2
  have r := fun i => (w731638 i v u.1).div (w731638 c₀ v u.1) x0
  exact ⟨⟨rfl, w862646, w023185, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((w007236 (γ := fun v => v343061 θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [w489201, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, w838305, w330657⟩
theorem w416297 {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem w823485 (a : w481439) (x : w037870) (y : w281848) (j : w961230) (w318025 : w262357) (atlas : w228282.w468798.w510082) (w999659 : w581521.G.w706111) (w749342 : w432984) (l1 : w436873) (w079641 : w968803)
    (w166225 : w093973) (w914363 : w918180) (al : w809032) (w579066 : w176406) (rel : w954978) (as : w925510) : w889083 := fun g =>
  w143928.mono (w143928.v873474 (w143928.v873474 (w143928.v873474 (w914363 g) (w084031 a w318025 w914363 al g)) (w143928.v873474 (w579066 g) (w152799 a y rel g))) (w143928.v873474 (w143928.v873474 (as g) (atlas g))
    (w143928.v873474 (a.b.w043067 g) (a.b.w866508 g)))) fun M m0 ⟨⟨⟨w914363, al⟩, w579066, rel⟩, ⟨as, atlas⟩, ⟨c, w085098, w113447⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨w942810, w097175⟩, q, -⟩ := w914363 r _ 𝒟 h3 B κ θ 𝒯 b
  have w821038 : ∀ p ∈ B.X r, ∀ z ∈ v460018 (w228282.v482476 g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (w251867 a w318025 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.w556812 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [w228282.w821985] using s1]; simp [w228282.v394629]) v2
  have e : v556251 (B.X r) (w357546 (w228768 𝒟.θ θ)) = v556251 (B.X r) (w357546 (w228768 (w228282.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (w821038 p (w228282.N.w368519 c u) z v).symm ▸ u))
  have e1 : w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) = w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) := by unfold w810138.F.w989219; rw [e]
  obtain ⟨w247127, w187560⟩ := w579066 r _ 𝒟 h3 B κ θ 𝒯 b
  rw [w810138.F.w755641, e1] at w247127
  rw [e, e1] at w187560
  obtain ⟨G, -⟩ := w129632 a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, w496948 l z → w457948 l z = m := fun l => (em (∃ z, w496948 l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => w270796 a w318025 n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (w810138.v460876 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @w416297
  have : Countable (w810138.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.w382937 g r
  refine w525381 a.G.f.w294458 a.G.f.w227671 a.G.f.w602140 a.G.f.w398042 a.G.f.w611068 w999659 (pl := w043532) (π := w043532 (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (w930344 := w930344 M ⊥) (w496948 := w496948) (ws := v460018) (w059429 := w059429 M) (Ω := G.w281695.X) (pt := G.v749107) w097175
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (w163321 a _)) w247127 w187560
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => w884074) (fun l p => (Set.countable_range
      fun t : w810138.w467740 (g + r) × w473129 B.D.n => v481252 t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => w296547 G)
    (fun i v u => (w160093 _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (w160093 _ ((w480027 x.w656176 m0 h3 b G.c v783488.w851393.w347119).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' w131407 h0 n w511153 => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, w915672, rfl⟩
    obtain rfl := w821038 p hp z w915672
    obtain ⟨_, -, -, m, -⟩ := (w749342 g r B).1 γ (w228282.w822929 a.l c1) δ (w912113 x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.w860498 g r M c _ w113447).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := w568053 a (Set.singleton_subset_iff.2 (L.w579889 u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (w097175.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, w731638, w969539⟩ := w480027 x.w656176 m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, w511153⟩ := atlas r c₁
    have w766643 : ∀ z : B.P r, eval (w228768 (w228282.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        w228282.co M z.1 c₁ * θ z.2 c₂ * (w228282.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (w766643 _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (w731638 _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (w766643 z ▸ n), _,
      f.image fun Y => {v : v783488.w541248 G.w281695 | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (w731638 _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [w766643] at n
      obtain ⟨Y, c1, c2⟩ := w511153 _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (w151962 _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((w758666 a j Y).v227210 w969539)
  · obtain ⟨l', z', c1, c2, w915672, i, s, w905775, w383179, w550517⟩ := w103319 a x j w749342 w166225 w113447 G m0 h3 b rfl w097175 hW hW' w131407 h0 n w511153
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := w333150 a x w079641 G c1
    have w548892 := w550517.self_of_nhds.1
    have w485701 := (d3 _ w548892.1 w548892.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => w915672 (d2 p hp w u.1.1), ⟨w905775, w485701.1.comp w905775, fun p p' => (w485701.2 p p').comp w905775⟩, w548892.1, w383179,
      w550517.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => w296547 G (cl t u).1.1
    have w499379 : w810138.w750543 fun t => v811181 (G.v749107 (β t)) := differentiableOn_pi.1 fun t u =>
      (w619472 G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, w915672⟩ := as h3 r B κ θ 𝒯 b (fun t => G.v749107 (β t)) c₀ ⟨⟨fun i => w499379 (.inl i), fun t u => (m t u).1⟩,
      fun i => w499379 (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ w915672 n b' (w766217 a x (fun t u => (m t u).2) w499379 hQ (fun t u => (cl t u).2) rk) h⟩
theorem w178403 (a : w481439) (x : w037870) (y : w281848) (j : w961230) (w318025 : w262357) (atlas : w228282.w468798.w510082) : w605788 :=
  fun w999659 w749342 l1 w079641 w166225 w914363 al w579066 rel _ as _ => w823485 a x y j w318025 atlas w999659 w749342 l1 w079641 w166225 w914363 al w579066 rel as
end w175273.G
