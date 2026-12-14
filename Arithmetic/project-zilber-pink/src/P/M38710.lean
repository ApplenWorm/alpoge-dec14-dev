import P.M42011

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem w956559 {T U : ℂ → w300491 (g + r)} (hT : w481202 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (w094317 : ∀ t, U t = T t + v394629 g (Matrix.of (S (T t)))) :
    w750543 (w536605 U) := fun p => by
  simp only [w536605, w094317, Matrix.add_apply, v394629, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (w377637 hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem w164644 (l : w326116) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : w300491 (g + r)} (hp : p ∈ w982834 g r) :
    (w821985 ℂ 𝔲).map (w255345 ℂ g r) ≤ w481299 (v482476 g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, w066881⟩ := ((l.w556812 g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, w087246, w105579⟩ := l.w262752 g r _ _ m1
  refine w105579 _ fun P hP => ?_
  rw [funext fun t : ℂ => w087246 P hP (p + t • w255345 ℂ g r S) (w066881.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem w076997 {T : ℂ → w300491 (g + r)} (hT : w481202 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : w300491 (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[w982834 g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (w377637 hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem w988507 (G : w486896) (l : w326116) (b : w920562) (ju : w704043) (w636601 : w718683) : w584686 := fun g =>
    w143928.mono (w143928.v873474 (w143928.v873474 (b.w043067 g) (ju g)) (w636601 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, w636601⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.w404797 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, w512847⟩ := s1 _ hp
  obtain ⟨w624511, -, -, S, w886459, w407511⟩ := s2 Z _ w512847
  obtain ⟨T, hT, e0, r1, -, r2, w080042⟩ := w877251 l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ w821985 ℂ 𝔲 ∧ p + v394629 g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (w076997 hT₁ w886459 w407511)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact w529582 _ hp)⟩
  rw [e0] at hp w624511 t2 ⊢
  have m := fun T h => ((l.w556812 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, w094317⟩ : ∃ U : ℂ → w300491 (g + r), ∀ t, U t = T t + v394629 g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ v460018 (v482476 g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, w094317 t⟩
  have a3 := w956559 hT (fun t h => (r1 t h).2.1) w094317
  have w560602 := a1 0 z0
  have w := fun T T' h h' => ((l.w077218 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.w946606 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((w636601 r 𝔲 D V hV _ hp).1 _ w560602.1 ((D.sep _ hp _ w560602.1).2 (w884074 _ w560602))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (w624511 w560602) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [w094317]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 w747348 w583709 => w988986 G hT.1 a3 (r2 _ h2) (U := w481299 (𝔩 ⊓ w240665 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (w080042 _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp w560602, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact w529582 _ (hT.2 t ht)
  rw [((l.w077218 g r _ _ w747348).2.2.2.1 _ ((m _ w560602.1).1.w831843 l)).2.2.1]
  exact ⟨w436666 l h w747348 w583709, w666415 le_sup_right _ (w164644 l D.symm w560602.1 (w961993 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [w094317, add_sub_cancel_left]; rfl⟩))⟩
end w228282
