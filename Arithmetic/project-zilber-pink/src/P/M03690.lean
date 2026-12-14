import P.M56106

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w547785 (T : w300491 (g + r)) : w240665 ⊥ T = v804134 T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem w931863 (τ : w300491 g) (v : w772616 g r ℝ) (s S : w300491 r) : v749107 τ v (S + s) = v749107 τ v s + v394629 g S := by
  ext i j
  simp only [v749107, v394629, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem w405555 (τ : w300491 g) (v : w772616 g r ℝ) (s : w300491 r) : v918804 (v749107 τ v s) = τ := by ext i j; simp [v918804, v749107]
theorem w173464 {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : w300491 r} (m : S ∈ w821985 ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem w728920 : w238469 (0 : v460876 g ℚ) := by simp [w238469]
def v157470 (S : w300491 r) (o : w570889 r) : ℂ := (fun j => (v821038 o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (v821038 o j : ℂ)) / 2
theorem w875545 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (w841755.off T h).2 none; hc (congrFun e _)
theorem w341602 (w747348 : w971503) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → w300491 (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ w982834 g r) (M : ℕ) (k : w247873 g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((w747348 g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem w521492 (w747348 : w971503) {M : ℕ} {T : w300491 (g + r)} (h : T ∈ w982834 g r) (c : w529675 g M) :
    co M T (none, c) = w814753 M (v918804 T) c := (((w747348 g r).1 T h).2.2.2 M (none, c)).2

variable (G : w486896) (l : w326116)
include l
theorem w933235 (w747348 : w971503) {T : w300491 (g + r)} (h : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) :
    T + v394629 g S ∈ w982834 g r ∧ ∀ M k, co M (T + v394629 g S) k = ex (v157470 S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.w176739 g r).1 T h
  obtain ⟨m, e1, e2, w694113, -⟩ := (l.w176739 g r).2.1 (v918804 T) h.2 (w340883 T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((w747348 g r).1 T h).2.2.2 M k).1, (((w747348 g r).1 _ m).2.2.2 M k).1, e1, e2, w694113,
    add_mulVec, dotProduct_add, add_div, w958366, v157470]
  ring
theorem w294847 {A : v460876 (g + r) ℚ} : w155687 A ↔ ∃ c a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.w057649 g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.w057649 g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem w679962 (b : w772616 g r ℚ) {c : w599178 r ℚ} (h : c.IsSymm) : v879467 (v453658 1 b c) :=
  (((l.w051665 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem w270377 {α : v460876 (g + r) ℚ} (h : v879467 α) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    w457948 (v804134 (w913766 α T)) (w913766 α T) = w457948 (v804134 T) T ∧ ∀ T', w668408 (v804134 T) T' → w668408 (v804134 (w913766 α T)) (w913766 α T') := by
  have := ((l.w207139 g r α h).2.2.2 _ _ ((l.w207139 g r α h).2.2.1 ⊥ T hT)).2.2
  rw [w547785, w547785] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem w828416 (b : w772616 g r ℚ) {c : w599178 r ℚ} (h : c.IsSymm) {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w772616 g r ℝ) {s : w300491 r}
    (hs : s.IsSymm) : w913766 (v453658 1 b c) (v749107 τ v s) = v749107 τ (v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v)) := by
  rw [((l.w176739 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.w586532 g).2.2.1 τ).1,
    show toR (1 : v460876 g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem w570589 : ∃ 𝔯 : Lie (g + r), ∀ T ∈ w982834 g r, w496948 𝔯 T ∧ (∀ T' ∈ w982834 g r, v918804 T' = v918804 T → T' ∈ v460018 𝔯 T) ∧
    w457948 (𝔯 ⊓ v804134 T) T + sd (v918804 T) ≤ w457948 (v804134 T) T := by
  obtain ⟨𝔭, hp, w233979⟩ := (l.w556812 g r).2.1
  refine ⟨mk true ⊥ (v527400 𝔭) (v638756 𝔭), fun T hT => ?_⟩
  have am := ((l.w556812 g r).2.2 T hT).1
  have h7 := (l.w717386 g r T hT).2.2.1
  obtain ⟨w881442, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((w294847 l).2 ⟨1, 0, 0, 0, w728920, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.w057649 g r).2.2.2 true ⊥ (v527400 𝔭) (v638756 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ w728920, w881442.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, w881442.2.2.2⟩
  generalize mk true ⊥ (v527400 𝔭) (v638756 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, w155687 A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (w294847 l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ w728920, w881442.2.1 S hS, e⟩
  have w831843 : v804134 T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (w294847 l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, w419095, w059037⟩ := (l.w057649 g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((w294847 l).2 ⟨0, 0, _, 0, w728920, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((w294847 l).2 ⟨0, 0, 0, _, w728920,
        (w419095.add (hS.smul _)).sub ((w881442.2.1 S' hS').smul _), rfl⟩)), w059037 ha w728920⟩
  have N := (((l.w556812 g r).2.2 T hT).2.2.2.1 𝔯 par).2 w831843
  have w : v599993 g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, w747348, w583709⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.w077218 g r 𝔯 T N).2.2.2.1 _ (am.w831843 l)).2.2.2.2 w831843
  have w' : v599993 g r ∈ 𝔯 ⊔ v804134 T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨w210497, -, w626790, w732350⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (w233979 T hT).2.1.ge h
    rw [(a7 ((w233979 T hT).1.w831843 l)).2.1] at this
    rw [w747348, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.w978231 g _).2.1 _ (((l.w717386 g r T hT).2.1 _ _ _ w210497).1.1
      (w626790 w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : v527400 𝔯 ≤ v527400 (𝔯 ⊔ v804134 T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have w066881 : v638756 𝔯 ≤ v638756 (𝔯 ⊔ v804134 T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : w810138.w457948 (⊥ : Lie g) (v918804 T) = 0 := by
      rw [w810138.w457948, show w398963 (⊥ : Lie g) = ⊥ by simp [w600514], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono w066881
    have := (w732350 N').2.2
    rw [e0, z] at w583709
    omega

theorem w064742 (k : w582045) (w747348 : w971503) (w841755 : w701186) (w391106 : w183430) (gc : w475022) : w214664 := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, w053715⟩ := w570589 G l (g := g) (r := r)
  have x0 := w875545 (w841755 g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have w067778 := w921498 F.w340002 (w814753 M (v918804 T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (w397363 F.w340002 (w814753 M (v918804 T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (w053715 T hT).2.2
  let Y : Lie (g + r) × w467740 g → Set (w300491 (g + r)) := fun p =>
    {x | w668408 p.1 x ∧ v918804 x = v089970 p.2.1 (v918804 T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.w511786 _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, w457948 (𝔯 ⊓ p.1) x ≤ w457948 (v804134 T) T - sd (v918804 T)}) w067778 ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := w053715 x hx.1.1
    obtain ⟨n', e, -⟩ := (l.w077218 g r 𝔯 x n).2.2.2.1 _ (hx.1.w831843 l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.w447628 g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (w341602 w747348 (fun a b => h.w464246 a b w hw.1) hw.2.1.1 M _).div
        (w341602 w747348 (fun a b => h.w464246 a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.w784722.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.w948529 _ w067778).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.w441847.1 hg.w670872 σ (fx _ ((le_sup_left : F.w340002 ≤ _) (w005768 hg.w441847.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (v918804 T) hT.2 (v918804 x) hx.2 (w864450
      (w147385 ((G.f.w524808 g M 𝒯 hg.w441847).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← w521492 w747348 hx, h.2, Pi.smul_apply, Pi.smul_apply, w521492 w747348 hT]; rfl⟩))
    have m : x ∈ Y (v804134 x, γ) := ⟨((l.w556812 g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (w391106 g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have w694113 := (w053715 x hx).2.2
    rw [w547785, w547785] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact w909157 par _ _⟩

theorem w525391 (k : w582045) (w747348 : w971503) (w841755 : w701186) (w627172 : w214664) : w775030 := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, w419095, hw⟩ := (l.w717386 g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.w751528 g r T a.1).2.2.2 _ (w679962 l v₀ w419095)
  have pβ := w679962 l (-v₀) w419095.neg
  have e := mul _ pβ
  rw [(((l.w051665 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show v453658 (1 * 1) _ _ = v453658 1 (0 : w772616 g r ℚ) 0 by simp [w601501],
    ((l.w051665 g r).1 ℚ).2.1, ((G.f.w586532 _).2.2.1 T).1] at e
  generalize w913766 (v453658 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.w556812 g r).2.2 T₁ m₁).1
  obtain ⟨w881442, -, eq, -⟩ := (l.w717386 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.w717386 g r T₁ m₁).2.1 _ _ _ w881442).1.1 (eq hw ▸ am)
  have up := (w270377 l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, w796195, -⟩ := (l.w176739 g r).1 T₁ m₁
  rw [← e1, w828416 G l _ w419095.neg (τ := v918804 T₁) m₁.2 _ w796195] at e
  have := map_mem_closure (f := fun p : w300491 g × w772616 g r ℝ × w300491 r =>
      v749107 p.1 (p.2.1 + w343542 (-v₀)) (p.2.2 + v708981 (w343542 (-s₀) + (2 : ℝ)⁻¹ • w601501 (w343542 (-v₀)) p.2.1)))
    (t := {T' ∈ v460018 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.w340002}) (x := (v918804 T₁, w340883 T₁, w833695 T₁))
    (s := {x ∈ v232593 (v918797 (v804134 T₁)) | w296332 x} ×ˢ (w343542 '' v527400 (v804134 T₁)) ×ˢ {s ∈ w821985 ℂ (v638756 (v804134 T₁)) | ∀ i j, s i j ∈ w849025})
    ((l.w176739 g r).2.2.2.2.2.1.comp (f := fun p : w300491 g × w772616 g r ℝ × w300491 r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold w601501; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.w121184 g _ _ a0, w902294 (Z := w343542 '' v527400 (v804134 T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [w343542]⟩ ?_ ?_ a1,
      w902294 (Z := {s ∈ w821985 ℂ (v638756 (v804134 T₁)) | ∀ i j, s i j ∈ w849025}) w527864 ⟨zero_mem _, fun i j => by simpa using w671990 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => w625930 (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [w343542]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [w343542]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ w849025 from mul_comm (y i j : ℂ) z ▸ w156926 _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, w573381, rfl⟩, hs, w986238⟩
  dsimp only at hτ cm hs w986238 ⊢
  have w685159 := w173464 w881442.2.1 hs
  obtain ⟨m₂, -, e2, w694113, -⟩ := (l.w176739 g r).2.1 τ cm.1 (w343542 v) s w685159
  constructor
  · rw [← w828416 G l _ w419095.neg cm.1 _ w685159]
    refine a.w784722.2 ((up _ (eq hw ▸ ((l.w717386 g r _ m₂).2.1 _ _ _ w881442).1.2 ?_)).up (a.w731507 l) a.2.1)
    rw [w405555, e2, w694113]
    exact ⟨(((G.f.w978231 g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, w573381, rfl⟩, hs⟩
  obtain ⟨m₃, -, w033666, w574061, -⟩ := (l.w176739 g r).2.1 τ cm.1 0 0 isSymm_zero
  have w394383 := ((G.f.w613409 g).2.2.2.2 τ cm.1).1
  have t0 : w279396 (w810138.v804134 τ) (⊥ : Submodule ℚ (w772616 g r ℚ)) ⊥ := ⟨w394383.2.1, by simp, by simp, by simp [w601501]⟩
  obtain ⟨mem, w085608, f1, f2⟩ := (l.w057649 g r).2.2.2 true _ _ _ t0
  have a3 := ((l.w717386 g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [w405555, w033666, w574061]; exact ⟨w394383, zero_mem _, zero_mem _⟩)
  have d := (((l.w717386 g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.w831843 l)).2.2
  rw [w085608, f1, f2, w405555, finrank_bot, finrank_bot, show w810138.w457948 (w810138.v804134 τ) τ = 0 from (G.f.w517453 g).2 τ cm] at d
  have d1 := w177861 (a3.w731507 l) (v749107 τ 0 0)
  have d2 := (w270377 l (w679962 l v isSymm_zero) m₃).1
  rw [w828416 G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + v708981 _ = 0 by simp [w601501, v708981, w343542]] at d2
  have m₄ := ((l.w176739 g r).2.1 τ cm.1 (w343542 v) 0 isSymm_zero).1
  have d3 := (w270377 l pβ m₄).1
  have w825593 := ((l.w751528 g r _ m₄).2.2.2 _ pβ).1
  rw [w828416 G l _ w419095.neg cm.1 _ isSymm_zero, zero_add] at d3 w825593
  have w485701 := w627172 g r M c 𝒯 hg _ w825593
  rw [w405555, show w397363 F.w340002 (w814753 M τ) = F.w340002 from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.w754668 g M hg.w441847.1 hg.w670872).2 τ cm c₀ c))] at w485701
  have hc : ∀ o, ex (v157470 s o) ∈ F.w340002 := fun o => by
    have := w156926 2⁻¹ (w685984 .univ fun i => w156926 (v821038 o i) (w685984 .univ fun j => w156926 (v821038 o j) (w986238 i j)))
    convert this using 1
    simp only [w849025, Set.mem_setOf_eq, v157470, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [w931863, (w933235 l w747348 w825593 w685159).2, (w933235 l w747348 w825593 w685159).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((w918285 k.hRK (w875545 (w841755 g r M c 𝒯 hg) w825593)).1 (by omega) _ _)

end w228282.C
