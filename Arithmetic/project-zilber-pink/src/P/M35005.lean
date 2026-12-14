import P.M09576

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def v099498 {G : ℕ} (F : v460876 G ℂ) (A B : w300491 G) : Matrix (w613553 G) (Fin G) ℂ := F * (fromRows A B : Matrix (w613553 G) (Fin G) ℂ)
theorem w096633 {G n : ℕ} (F : v460876 G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → w300491 G) (a : w613553 G) (j : Fin G) :
    v099498 F 1 (∑ s, t s • Ξ s) a j = v099498 F 1 0 a j + ∑ s, t s * v099498 F 0 (Ξ s) a j := by
  have : fromRows (1 : w300491 G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [v099498, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, v099498]
theorem w535018 {G : ℕ} (T k : w300491 G) (i j : Fin G) :
    (w073643 T * k) (inl i) j = (T * k) i j ∧ (w073643 T * k) (inr i) j = k i j := by simp [w073643, fromRows_mul]
theorem w965969 {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] w989181 G) (Λ : w300491 G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem w165781 (l : w326116) {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {𝔮 : Lie (g + r)} (hu : v482476 g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → w599178 r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (w649985 : ∀ a : Fin u → ℂ, ∑ i, a i • v708981 (w343542 (S i)) = 0 → ∀ i, a i = 0)
    {p : w300491 (g + r)} {β : (Fin z → ℂ) → w300491 (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (w747348 : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (w583709 : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, w668408 𝔮 (β w) ∧ β w ∈ D.v807956 F.w340002 p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ w481299 (v482476 g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → w989181 (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (w668408 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.v807956 F.w340002 p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = v394629 g ((Real.pi * I : ℂ)⁻¹ • v708981 (w343542 (S i))) := by
  let S' : Fin u → w300491 r := fun i => (Real.pi * I : ℂ)⁻¹ • v708981 (w343542 (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] w989181 (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => v394629 g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = v394629 g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (w906326 g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → w989181 (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have w327383 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    w823431 fun i j => w747348 i j _ (hR w hw)
  have w158012 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((w327383 w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have w953869 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((w327383 w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have w734432 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, w668408 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.v807956 F.w340002 p :=
    fun w hw => by
      obtain ⟨x1, w838305, -⟩ := w583709 _ (hR w hw)
      have y : Matrix.of (B w) ∈ v460018 (v482476 g 𝔲) (β (R w)) := by
        rw [(((l.w556812 g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [v708981, w343542]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.w784722.1 (w208748 hu _ y), y.1, fun f hf h0 =>
        (w858241 hf ((D.sep _ x1.1 _ y.1).2 (w884074 _ y))).2 (w838305.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨w158012 w hw, w734432 w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (w953869 w hw a).symm.trans e
    have w694113 : R a = 0 := (w583709 _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change w906326 g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (w320647 (S1 i) _)))
    rw [w694113, map_zero, zero_add] at e2
    have w033666 := w669583 ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have w574061 := w649985 (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using w033666)
    exact Fin.addCases (fun i => congrFun w694113 i) fun i => (mul_eq_zero.1 (w574061 i)).resolve_right hp
  · change _ = v394629 g (S' i)
    have w575353 : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (w394704 a i) _
    rw [w953869 w hw, w575353, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem w943584 (l : w326116) {ι : Type} {B : ι → w300491 (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, w668408 𝔮 (B w)) : ∃ (ω : ℕ) (w196953 : v460876 (g + r) ℂ) (Ξ : Fin ω → w300491 (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (w219224 : w300491 (g + r)), w219224.det ≠ 0 ∧ w073643 (B w) * w219224 = v099498 w196953 1 (∑ s, t s • Ξ s)) ∧
    ∀ w431854 T, w496948 w431854 T → (∀ w ∈ O, B w ∈ v460018 w431854 T) → ω ≤ w457948 w431854 T := by
  classical
  have ex : ∃ n, ∃ 𝔩, w496948 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ v460018 𝔩 (B o)) ∧ w457948 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).w831843 l, fun w hw => (h o ho).w784722.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, w570428, w074350⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.w447628 g r 𝔩 _ n1
  refine ⟨_, w676138 (B o), Ξ, fun w hw => ?_, fun w431854 T x y => ?_⟩
  · have := w570428 w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, w368920⟩ := this
    obtain ⟨w219224, w456038, w475049⟩ := ch.rat t ht
    rw [w368920] at w475049
    exact ⟨t, w219224, w456038, w475049⟩
  · obtain ⟨x1, w838305, w862646⟩ := (l.w077218 g r w431854 T x).2.1 _ (y o ho)
    rw [w074350]; exact Nat.find_min' ex ⟨w431854, x1, by rw [w838305]; exact y, w862646⟩

theorem w692899 {M : ℕ} (𝒥 : w007973 g r M) (T Δ : w300491 (g + r)) (k : w247873 g r M) :
    v680926 𝒥.η T Δ (inr (inl k)) = v680926 (F.v343061 (co M) 𝒥.c₀) T Δ k := rfl
theorem w720354 {M : ℕ} (𝒥 : w007973 g r M) (T : w300491 (g + r)) (k : w247873 g r M) : 𝒥.η T (inr (inl k)) = F.v343061 (co M) 𝒥.c₀ T k := rfl
theorem w134105 {G ω : ℕ} (w196953 : v460876 G ℂ) (Ξ : Fin ω → w300491 G) : ∃ w220534 : w016332 G ω → ℂ, ∀ ε i j,
    w220534 (ε, none, (i, j)) = v099498 w196953 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, w220534 (ε, some s, (i, j)) = v099498 w196953 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (v099498 w196953 1 0) (fun s => v099498 w196953 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem w712263 {M ω : ℕ} (𝒥 : w007973 g r M) (w220534 : w016332 (g + r) ω → ℂ) {f : (w247873 g r M → ℂ) → ℂ} (h : w682469 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.v343061 (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) w220534) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, w220442, w137746⟩ := w682469.ev o (e := fun (x : w181893 𝒥 ⊕ w016332 (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => w682469.v910903 _
  refine ⟨Q, w220442, fun T => ?_⟩
  rw [e, ← w137746]
  simp only [Sum.elim_inl, w720354]
theorem v951689 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w404988 : w703110) : w694770 := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 w511153 u S S1 w649985 p hp
  obtain ⟨β, ρ, hρ, w747348, w583709⟩ := w404988 g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.w627172 p = z at β w747348 w583709 ⊢
  obtain ⟨B, hB⟩ := w165781 l D hu S1 w649985 hρ w747348 w583709
  have w158012 := fun w hw => (hB w hw).1
  have w734432 := fun w hw => (hB w hw).2.1
  clear w747348 w583709 β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, w117811, m0⟩ := w511153 _ (w734432 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[w982834 g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(w158012 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (w734432 s hs).1.1⟩
  obtain ⟨ρ', w694965, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have w884653 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) w694965
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, w884653⟩
  have w986238 := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => w559613 b.hB1 𝒥 (w158012 w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, w196953, Ξ, ch, w809400⟩ := w943584 l (B := fun s => Matrix.of (B s)) w884653 fun w hw => (w734432 w (hb hw).2).1
  obtain ⟨w220534, hc⟩ := w134105 w196953 Ξ
  have := 𝒥.w361913.1
  obtain ⟨w, hw, gen⟩ := k.w966324 _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) w220534) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((w986863 _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact w239122 (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (w986238 s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, w219224, w456038, w303567⟩ := ch w hw
  obtain ⟨w802905, w538570, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, w079641⟩ := w108093 b.hB1 (b.w860498 g r M c 𝒯 hg) w802905 w538570
  have w419095 := w182555 (w158012 w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := v904143.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (w079641 _ (w419095 a) ((w965969 _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have w222759 := fun 𝒳 x1 w838305 w862646 => l.w966735 g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (w158012 s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 w838305 (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) w862646⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, w682469 𝒥.k₀ f → f (F.v343061 (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.v343061 (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, w220442, w137746⟩ := w712263 𝒥 w220534 hf
    rw [w137746] at h0 ⊢
    exact gen _ ⟨Q, w220442, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ v460018 (w240665 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := w222759 ((fun γ : w467740 (g + r) => v089970 γ.1 '' v460018 (w240665 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (w457624 g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (w505147 G l D.symm (w822929 l hγ) w802905).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, w838305⟩ := ((G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.w340002 inferInstance _ w802905).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.w946606 g r M c 𝒯 hg 𝔲 D).2.1 F.w340002).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.w361913.2 (h2 m), fun _ => rfl⟩ (by
              rw [w949402, w145791 h1]; exact mul_eq_zero_of_right _ h0)
            rw [w949402, w145791 h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.v807956 F.w340002 _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, w838305.symm⟩
    exact fun s hs => (w505147 G l D.symm (w822929 l hγ) w802905).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, w490815⟩ : ∃ x : w524132 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) w220534 k) ∧
      (∀ j k, x (inr (inl (j, k))) = v680926 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) w220534)
      (Sum.elim (fun e => v680926 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, v957874 x ε i j = (w073643 (Matrix.of (B w)) * w219224) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [w303567, w096633]
    simp only [v957874, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : v957874 x true = w219224 := by ext i j; exact (el _ i j).trans (w535018 _ _ i j).2
  have e2 : v957874 x false = Matrix.of (B w) * w219224 := by ext i j; exact (el _ i j).trans (w535018 _ _ i j).1
  refine ⟨𝒥, w117811, ω, w809400 𝔮 p (hp.w831843 l) fun s hs => hp.w784722.2 (w734432 s (hb hs).2).1, Matrix.of (B w), x,
    (w734432 w (hb hw).2).1, (hb hw).1, (w734432 w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, w419095 _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 w838305 w862646 => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := w080072 (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) w220534)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (w986238 w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, w692899, (hB w (hb hw).2).2.2.2 i, w718736 l b.hB1 w802905 _ (D.symm _ (S1 i)), Sum.elim_inl, w720354]
  · simp only [w490815, v2, w692899, l1]; exact hl j j'
  · obtain ⟨X, w223984, y2⟩ := w222759 𝒳 x1 w838305 fun s hs => w862646 _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, w223984, y2 ⟨w, hw, rfl⟩, fun w431854 w501625 w822701 => ?_⟩
    obtain ⟨w372155, w556408, -⟩ := (l.w077218 g r w431854 _ w501625).2.2.2.1 _ ((((l.w556812 g r).2.2 _ w802905).2.2.2.2.2 𝔲 D.symm).1.w831843 l)
    exact w809400 _ _ w372155 fun s hs => by rw [w556408]; exact ⟨w822701 (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end w228282
