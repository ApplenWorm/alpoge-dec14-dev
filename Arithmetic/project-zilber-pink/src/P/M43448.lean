import P.M87988
import P.M89540

set_option autoImplicit false
noncomputable section
namespace w399838.w909238.w927134
open w581521 MvPolynomial w399838.K Metric Filter Topology
open w810138 (w478944)
open w341589 (w084188 w726966)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem w287393 {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ w915899 X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem w010538 {D : w063846} (c : v783488.w122178 D) (p : w295602 D.n ℝ → μ → ℂ) : w915899 D.X p = w915899 c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × w463224 κ k → ℂ}
theorem w301269 (w464246 : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => v644959 (v958648 (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : w463224 κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [v644959, v958648, w759373]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (w464246.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem v537254 (w733344 : w646023) (w510753 : w854589) (o : IsOpen Ω) (w236842 : Bornology.IsBounded Ω) (w464246 : DifferentiableOn ℂ θ Ω) (w614456 : v111648 Ω θ) (w450000 : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, w767388 (w915899 Ω θ) Y' k (v958648 (γ t)))
    (L : w141077 Ω fun v => v644959 (v958648 (γ 0)) (θ v)) {x} (m : x ∈ w915899 Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => v644959 (v958648 (γ t)) x) (e • v644959 (v958648 (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have w586492 := g 0 (mem_ball_self one_pos)
  have E := (w726966 w586492.hom w450000 Ω θ).symm.trans w586492.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, v644959 (v958648 (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, w287393 θ m, rfl⟩
  have w309973 := w301269 w464246 d
  have w300789 : v111648 Ω fun v => v644959 (v958648 (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, w207706⟩ := w614456 v m v' m' (w586492.inj _ (w287393 θ m) _ (w287393 θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(w207706 w o).1, w341589.w888275 w586492.hom (w207706 w o).2⟩⟩
  have nz : ∀ v ∈ Ω, v644959 (v958648 (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := w510753 N μ Ω _ o w236842 w309973 (w733344 N μ Ω _ o L w300789) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => v644959 (v958648 (γ t)) (θ v)) 0 :=
    (w309973.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [w084188 w586492.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => w084188 (g t u).hom s _)
end

theorem w750059 (w130284 : v783488.w832119) (w702372 : w995890) (l1 : w534564) (w733344 : w646023) (w510753 : w854589) (w754461 : w322647) (w345994 : w176990) : w933428 := by
  intro D M κ _ θ 𝒯 M0 w654583 B μ _ k a₀ w450000 h w136914 R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨w464246, li, w614456⟩ := w702372 D M κ θ 𝒯 M0 w654583 B c
  have w037855 : v601406 c.Ω (fun v => θ (c.pt v)) fun v => v644959 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, w042049⟩ := w136914 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => w042049 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 w464246 li w450000 h w037855
  rw [w010538 c θ] at y
  rw [w010538 c fun y => v644959 a₀ (θ y)] at y'
  have z : 0 ∉ w915899 c.Ω fun v => v644959 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (w037855 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small w754461 w345994 b n n' l y y' z g₀ fun γ d g x m =>
    v537254 w733344 w510753 c.op.1 c.op.2.2.1 w464246.differentiableOn w614456 w450000 z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((w010538 c θ).le (w287393 θ m))⟩

end w399838.w909238.w927134
