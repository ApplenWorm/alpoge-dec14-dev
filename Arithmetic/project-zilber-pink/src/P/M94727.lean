import P.M65202
import P.M80572

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.w129794
open Matrix Complex w581521 Filter Topology w892357 w175273.L
open w810138 (w300491 w478944)
open w810138.F (w357546)
open w810138.w468798 (v017302)
open w228282 (co v708981 w833695 w982834)
open w228282.w468798 (w370598 w719675)
variable {n g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {D : w194980 n} {μ₀ : w295602 n ℂ} {𝔲 : w228282.Sub r}
theorem _root_.w740358.w389604 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (y : w037870) (w965372 : w048350) (d : w262357) (t : w432984) (lc : w390167) (w097175 : w740358.w282578 w568087) (w914363 : w740358.w918180 w568087) (al : w740358.w809032 w568087) (w293545 : w390190) (w109143 : w781405)
    (w603763 : w594480) (w807418 : w277387) (fx : w935359) (im : w710694) : w740358.w772392 w568087 := fun g => w056784.w054713.mono (w056784.w054713.v873474 (w056784.w054713.v873474 (lb.good g) (w097175 g))
      (w056784.w054713.v873474 (w914363 g) (w056784.w054713.v873474 (al g) (w740358.w084031 lb a d w914363 al g)))) fun M M0 ⟨⟨⟨c, w085098, w113447⟩, w097175⟩, w914363, al, a0⟩ r 𝔲 𝒟 w654583 B κ _ θ w111452 b
        n D μ₀ e Γ h₀ gp W cl => by
  have w841755 := a.b.w860498 g r M c w085098 w113447
  obtain ⟨-, w097175⟩ := w097175 r 𝔲 𝒟 w654583 B κ θ w111452 b
  obtain ⟨⟨𝒯, w457948⟩, w914363, -⟩ := w914363 r 𝔲 𝒟 w654583 B κ θ w111452 b
  have top : v232593 D μ₀ ⊤ = v202846 D μ₀ := Set.ext fun μ => and_iff_left (w581521.L.w395428.2 fun _ => trivial)
  obtain ⟨ad, un, w784294⟩ := (w293545 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have w962180 : w496948 (e.w573261 ⊤) (e.σ μ₀) := ⟨ad.1.w831843 a.l, w581521.L.w115923 ad.2⟩
  obtain ⟨G, Φ, π, w656176⟩ := w281695 a y d t lc w965372.w367541 M0 w654583 w962180
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 w654583 B κ θ w111452 b _ _ w962180 (un le_top)).1
  have w743629 := (a0 r 𝔲 𝒟 w654583 B κ θ w111452 b _ _ w962180).1
  rw [w784294, top] at w656176 z₁ w743629
  have X := fun μ m => w656176.im.2 ⟨μ, m, rfl⟩
  have st := (((w603763 n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ v202846 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ w059429 M {x} → w478944 (w228768 𝒟.θ θ x) (w228768 𝒟.θ θ z) := fun x m z m' i => (w097175 x m z m').2
    (w253176 (W' := v460018 _ x) (Set.singleton_subset_iff.2 ⟨w228282.w529582 _ m.1, w105584 m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ v202846 D μ₀, w478944 (w228768 𝒟.θ θ (e.σ μ)) (w228768 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((w097175 _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, w478944 (w228768 𝒟.θ θ (e.σ μ)) (w228768 𝒟.θ θ z)}
  have w042049 : ∀ z ∈ V, ∃ μ ∈ W, z ∈ w059429 M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (w228282.w858241 (s₁ k) j).2 ((z₁.le (w884074 ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (w615675 j (w152722 (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ w357546 (w228768 (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((w914363 ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨w401981 k, μ, i, w615675 j ((w097175 x m z (w401981 k)).2 (w884074 k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := w743629.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := w042049 z j
    (z₀.le (w253176 (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ w059429 M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F w768789 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s w768789
  obtain ⟨c₀, 𝒰, c0, w613781, un⟩ := w405995 a y w965372 M0 w113447 b w457948 (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π w656176 w743629
  obtain ⟨φ, g1, -, g2, w731638⟩ := v054334 a w109143 w807418 fx im h₀ e gp le_rfl y.lv w841755 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ w370598 (B.X r) (w228768 (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := w656176.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := w656176.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := w656176.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.w967535 fun φ => (Submodule.mem_bot ℚ).1 (w581521.L.w395428.1 s0 φ)
    rw [← e1, ← e2, w581521.L.w611040, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' w613781
  obtain ⟨P, zc⟩ := o.w131620 ⟨v, m₁⟩
  obtain ⟨w731638, w969539⟩ := w731638 _ G Φ π 𝒰 U subset_rfl w656176 c0 o
  obtain ⟨U', -, u1, w780697, P', -, w991243⟩ := v783488.P.w279251 a.G.f.w575371 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    w731638 (fun γ u v m => g2 v m _ (U.w050415 γ u v m).1 (U.w050415 γ u v m).2.symm) w969539
  rw [u1, w780697] at w991243
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 w991243 fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (w228282.w979088 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (w228282.w468798.w946970 _ _ (B.X r) (w228768 (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨w613781, by rw [← e1, ← show U.x v = w719675 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((w228282.w858241 l (w369028 y w841755 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := w042049 z j
    refine (w228282.w858241 l (w369028 y w841755 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 w991243 _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F w768789))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end w175273.w129794
end
