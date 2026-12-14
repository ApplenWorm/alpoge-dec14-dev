import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w921727

noncomputable section

open Filter Topology

theorem w649373 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (w081924 : ∀ x y, f (x + y) = f x + f y) (w239453 : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := w081924, map_smul' := fun c y => w239453 c y } : E →ₗ[ℂ] F)).analyticAt x

theorem w531689 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem w291559 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in w947202, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem w780788 {ℓ : ℕ} (π : w478944 ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in w947202, ‖π.lam m‖ < ε := by
  have := π.w378891.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem w568018 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ} {π : w478944 ℓ}
    (hA : w668408 T π S) {ε : ℝ} (hε : 0 < ε) : w662836 S (fun m x => ‖π.v885041 m x.2‖ < ε) := by
  filter_upwards [hA 1, w291559 hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem w448607 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold w478944.arg w478944.v885041 w221971
  fun_prop

def w808120 {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem w122974 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (w808120 R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem w606835 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (w221876 : R 0 = 0)
    (v : Fin N → ℂ) : w808120 R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have w783849 : R (0, 0) = 0 := w221876
  simp [w808120, w783849]

theorem w554878 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (w221876 : R 0 = 0) :
    w808120 (N := N) R 0 = 0 := by
  exact w606835 (N := N) w221876 0

theorem w856462 {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    w808120 R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      w808120 R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [w808120]

theorem w562535 {N ℓ : ℕ} {π' π : w478944 ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.v885041 m E) = R (π'.lam m, π'.v885041 m E)) (y : X N ℓ) :
    w808120 R (π'.arg m y) = π.arg m y := by
  simp only [w808120, w478944.arg]
  rw [← hm y.2]

def v987712 {ℓ : ℕ} (π₁ π₂ : w478944 ℓ) : w478944 ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  w427085 m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.w427085 m i
    · rw [Fin.append_right]; exact π₂.w427085 m i
  w378891 := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) w947202 (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.w378891 i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.w378891 i

variable {ℓ : ℕ}

theorem w375151 (π₁ π₂ : w478944 ℓ) (m : ℕ) (i : Fin π₁.r) :
    (v987712 π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem w913851 (π₁ π₂ : w478944 ℓ) (m : ℕ) (i : Fin π₂.r) :
    (v987712 π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem w721127 (π₁ π₂ : w478944 ℓ) (m : ℕ) (i : Fin π₂.p) :
    (v987712 π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem w578757 (π₁ π₂ : w478944 ℓ) (i : Fin π₂.p) :
    (v987712 π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem w179190 (π₁ π₂ : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (v987712 π₁ π₂).v885041 m E (Fin.castAdd π₂.p j) = π₁.v885041 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      w221971 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem w613097 (π₁ π₂ : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (v987712 π₁ π₂).v885041 m E (Fin.natAdd π₁.p j) = π₂.v885041 m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      w221971 (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem w539361 (π₁ π₂ : w478944 ℓ) : v162585 (v987712 π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    w649373 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (w375151 π₁ π₂ m i).symm)
    (funext fun j => (w179190 π₁ π₂ m E j).symm)

theorem w773128 (π₁ π₂ : w478944 ℓ) : v162585 (v987712 π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    w649373 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (w913851 π₁ π₂ m i).symm)
    (funext fun j => (w613097 π₁ π₂ m E j).symm)

theorem w605081 {N : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} {π₁ π₂ : w478944 ℓ} (h₁ : w668408 T π₁ S)
    (h₂ : ∀ C : ℝ, w662836 S (fun m x => ∀ j, ‖π₂.v885041 m x.2 j‖ ≤ T m ^ (-C))) :
    w668408 T (v987712 π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(v987712 π₁ π₂).v885041 m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [w179190]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [w613097]; exact hm₂ x hx i

theorem w494344 : w211692.F.w174299 := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, w371698⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, w242119⟩ := hB
  filter_upwards [w780788 π hε, w568018 hT hA hε, w291559 hT hη hε, w242119]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.v885041 m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((w448607 π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => w371698 _ hy

theorem w371135 : w211692.F.w812678 := w211692.F.w681917

theorem w319422 : w211692.F.w941773 := by
  intro N ℓ T S π₁ π₂
  refine ⟨v987712 π₁ π₂, w539361 π₁ π₂, w773128 π₁ π₂, fun h₁ h₂ => w605081 h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem w930372 : w211692.F.w486760 := by
  intro N ℓ S π' π Φ f ⟨R, hR, w221876, w907243⟩ ⟨hΦ, γ, hγ, w408410⟩
  refine ⟨fun w => Φ (w808120 R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (w122974 hR) (w554878 w221876)
  · filter_upwards [w408410, w907243] with m hm w944736 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, w562535 w944736 y]

theorem w089133 : w211692.F.w766113 := by
  intro N ℓ T hT S s π' π A P ⟨hsN, w223311, hP⟩ ⟨R, hR, w221876, w907243⟩ hA'
  have w432827 : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, w402961⟩ := Metric.eventually_nhds_iff_ball.1 w432827
  have w740289 : w662836 S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.v885041 m x.2)) := by
    filter_upwards [w780788 π' hε, w568018 hT hA' hε] with m h1 h2 x hx
    apply w402961
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (w808120 (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (w122974 (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [w554878 w221876] at this
  refine ⟨fun j w => P j (w808120 R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, w531083, hnd, w641831⟩ := hP j
    refine ⟨hPa.comp_of_eq (w122974 hR) (w554878 w221876),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually w531083).mono fun w hw => hw
    · have w990265 : (fun u : ℂ => P j (w808120 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (w626790 N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (w626790 N j)) :=
        funext fun u => by rw [w606835 w221876]
      show ¬ ((fun u : ℂ => P j (w808120 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (w626790 N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [w990265]; exact hnd
    · filter_upwards [w641831, w907243, w740289] with m hm w944736 w934791 x hx
      obtain ⟨hz, w713276⟩ := hm x hx
      have w379370 := w562535 (N := N) w944736 x
      refine ⟨by show P j (w808120 R (π'.arg m x)) = 0; rw [w379370]; exact hz, ?_⟩
      have w513159 : DifferentiableAt ℂ (P j) (w808120 R (π'.arg m x)) := by
        rw [w379370]
        by_contra hd
        exact w713276 (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (w808120 (N := N) R) (π'.arg m x) :=
        (w122974 (w934791 x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (w808120 R w)) (π'.arg m x) := w513159.comp _ hgd
      rw [w531689 hd]
      have hl : (fun u : ℂ => P j (w808120 R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (w626790 N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (w626790 N j))) :=
        funext fun u => by rw [w856462, w379370]
      rw [hl, ← w531689 (by rw [← w379370]; exact w513159)]
      exact w713276
  · filter_upwards [w907243] with m w944736
    ext y
    simp only [w381933, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [w562535 w944736 y]

theorem w587839 : w211692.F.w878739 := by
  intro N ℓ T S π k μ hμ
  let π₂ : w478944 ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨v987712 π π₂, w539361 π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => w913851 π π₂ m i⟩,
    fun h => w605081 h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem w435393 : w211692.F.w037118 := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : w478944 ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨v987712 π π₂, w539361 π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨w578757 π π₂ i, fun m => w721127 π π₂ m i⟩⟩,
    fun h hnew => w605081 h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem w104790 : w211692.F.w487544 := by
  intro ℓ π j b hb hbt
  let π₂ : w478944 ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.w427085 m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨v987712 π π₂, w539361 π π₂, ⟨Fin.natAdd π.r 0, fun m => w913851 π π₂ m 0⟩,
    Fin.natAdd π.p 0, w578757 π π₂ 0, fun m => w721127 π π₂ m 0⟩


theorem w600378 (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0)) (m : ℕ) :
    (π.w453730 b hb w605702).lam m = Fin.append (π.lam m) (b m) := rfl

theorem w788450 (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.w453730 b hb w605702).v885041 m E j = π.v885041 m E j / b m j := by
  show π.c m j / b m j * w221971 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * w221971 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem w929364 (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b w947202 (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) w947202 (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.w378891 i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def w883154 (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem w114778 (r p : ℕ) : AnalyticAt ℂ (w883154 r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    w649373 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      w649373 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      w649373 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem w258831 (r p : ℕ) : w883154 r p 0 = 0 := by
  ext i <;> simp [w883154]

theorem w593277 : w211692.F.w647100 := by
  intro N ℓ T hT S π b hb hbt w108647
  have w605702 := w929364 π b hbt
  refine ⟨w605702, ⟨w883154 π.r π.p, w114778 π.r π.p, w258831 π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.w453730 b hb w605702).lam m (Fin.castAdd π.p i)
      rw [w600378, Fin.append_left]
    · show π.v885041 m E j = (π.w453730 b hb w605702).lam m (Fin.natAdd π.r j) * (π.w453730 b hb w605702).v885041 m E j
      rw [w600378, Fin.append_right, w788450, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), w108647, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.w453730 b hb w605702).v885041 m x.2 j = π.v885041 m x.2 j / b m j from w788450 π b hb w605702 m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace w463209

theorem w869576 {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨w858269, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨w858269, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', w687631⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, w687631⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem w980153 {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem w526334 {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end w463209

theorem w207411 : w211692.F.w459733 := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, w750531⟩ := hS
  have w462571 : Tendsto (fun m => T m ^ (η / 2)) w947202 atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have w000881 : ∀ᶠ m in w947202, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, w462571.eventually_ge_atTop (Fintype.card ι : ℝ),
      w750531, hcov] with m hm hn w898539 w672386
    have w713276 : (S m).Nonempty := w463209.w526334 hm w898539
    obtain ⟨B, hB, hc⟩ := w463209.w869576 (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := w672386 x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) w713276
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, w463209.w980153 hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := w898539
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset w000881 ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem w872669 : w211692.F.w648031 := by
  classical
  intro α T hT S η hη hS w511153 hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ w511153 m, x ∈ B') → (S m).Nonempty →
      B ∈ w511153 m ∧ (S m).card ≤ (w511153 m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ w511153 m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := w463209.w869576 (S m) (w511153 m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose w439279 hBf using hex
  have key : ∀ᶠ m in w947202, w439279 m ∈ w511153 m ∧ T m ^ (η / 2) ≤ ((S m ∩ w439279 m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm w898539 w672386
    obtain ⟨hB, hc⟩ := hBf m w672386.2 (w463209.w526334 hm w898539)
    refine ⟨hB, w463209.w980153 hm (Nat.cast_nonneg _) w672386.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := w898539
      _ ≤ (((w511153 m).card * (S m ∩ w439279 m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((w511153 m).card : ℝ) * ((S m ∩ w439279 m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ w439279 m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨w439279 m, hm.1, Finset.inter_subset_right⟩⟩

end w211692.F.w921727
