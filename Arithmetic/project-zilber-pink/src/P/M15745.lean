import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w493309

noncomputable section

open Filter Topology

def w935530 {ℓ : ℕ} (π w323966 : w478944 ℓ) : w478944 ℓ where
  r := π.r + w323966.r
  p := π.p + w323966.p
  lam := fun m => Fin.append (π.lam m) (w323966.lam m)
  c := fun m => Fin.append (π.c m) (w323966.c m)
  κ := Fin.append π.κ w323966.κ
  w427085 := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.w427085 m i
    | right i => simpa using w323966.w427085 m i
  w378891 := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.w378891 i)
    | right i => simpa using (tendsto_pi_nhds.1 w323966.w378891 i)

theorem w449724 {ℓ : ℕ} (π w323966 : w478944 ℓ) (m : ℕ) :
    (w935530 π w323966).lam m = Fin.append (π.lam m) (w323966.lam m) := rfl

theorem w297116 {ℓ : ℕ} (π w323966 : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (w935530 π w323966).v885041 m E = Fin.append (π.v885041 m E) (w323966.v885041 m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [w478944.v885041, w935530]
  | right i => simp [w478944.v885041, w935530]

def w791638 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def w218556 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def w578995 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨w791638 r1 r2 p1 p2 N, (w791638 r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def w349374 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨w218556 r1 r2 p1 p2 N, (w218556 r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem w332137 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    w578995 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem w192050 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    w349374 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem w352974 {N ℓ : ℕ} (π w323966 : w478944 ℓ) (m : ℕ) (y : X N ℓ) :
    w578995 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (w323966.lam m) i
  · funext i
    show (w935530 π w323966).v885041 m y.2 (Fin.castAdd w323966.p i) = π.v885041 m y.2 i
    rw [w297116]
    exact Fin.append_left _ _ i

theorem w838850 {N ℓ : ℕ} (π w323966 : w478944 ℓ) (m : ℕ) (y : X N ℓ) :
    w349374 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m y) = w323966.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (w323966.lam m) i
  · funext i
    show (w935530 π w323966).v885041 m y.2 (Fin.natAdd π.p i) = w323966.v885041 m y.2 i
    rw [w297116]
    exact Fin.append_right _ _ i

theorem w846430 {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) (π w323966 : w478944 ℓ) (h1 : w668408 T π S)
    (h2 : w668408 T w323966 S) : w668408 T (w935530 π w323966) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 w304552 x hx
  have a := hm1 x hx
  have b := w304552 x hx
  rw [w297116]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem w186821 {N ℓ s : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) (π w323966 : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : w184553 T S s π A P) (w004698 : w668408 T w323966 S) :
    w184553 T S s (w935530 π w323966) A (fun j w => P j (w578995 π.r w323966.r π.p w323966.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, w846430 T S π w323966 hA w004698, fun j => ?_⟩
  obtain ⟨han, w578199, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (w578995 π.r w323966.r π.p w323966.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((w578995 π.r w323966.r π.p w323966.p N).analyticAt 0)
  · have ht : Tendsto (w578995 π.r w323966.r π.p w323966.p N) (𝓝 0) (𝓝 0) := by
      simpa using (w578995 π.r w323966.r π.p w323966.p N).continuous.tendsto 0
    refine (ht.eventually w578199).mono fun w hw => ?_
    simp only [w332137] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have w379370 := w352974 (N := N) π w323966 m x
    refine ⟨by beta_reduce; rw [w379370]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra w005494
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt w005494]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (w578995 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m x)) := w379370 ▸ hd.hasFDerivAt
    have hh := (hg.comp ((w935530 π w323966).arg m x) (w578995 π.r w323966.r π.p w323966.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have w573381 := congrArg (fun L => L ((0, 0, A.symm (w626790 N j)) : (w935530 π w323966).W N)) hh
    exact w573381.symm.trans h0

theorem w281501 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : v623521 N ℓ} (h : Base T S) (hs : w538744 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, w758804 h hs⟩

theorem w617239 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : v623521 N ℓ} {π : w478944 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : w184553 T S s π A P) (hs : w538744 S' S) : w184553 T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => w758804 (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, w758804 (h3 j).2.2.2 hs⟩⟩

theorem w448607 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have w247376 : Continuous fun E : Fin ℓ → ℂ => π.v885041 m E := by
    refine continuous_pi fun j => ?_
    simp only [w478944.v885041, w221971]
    fun_prop
  exact continuous_const.prodMk ((w247376.comp continuous_snd).prodMk continuous_fst)

theorem w346028 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) (π : w478944 ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : w668408 T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    w662836 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, w242119⟩ := hB
  have h1 : ∀ᶠ m in w947202, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.w378891 ε hε
  have h2 : ∀ᶠ m in w947202, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in w947202, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, w242119, hA 1] with m hm1 w304552 w078760 w220255 w390114 x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [w478944.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((w390114 x hx).trans_lt w078760) ((w220255 x hx).trans_lt w304552))
  exact Filter.mem_of_superset ((w448607 π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem v233583 {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (w759487 : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (w783857 : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have w779249 : ∀ y, G d y = 1 := fun y => by simp [G]
  have w568790 : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using w783857 ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, w779249, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have w927284 : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [w779249] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, w927284⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact w927284 (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have w450980 : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((w759487.and hz).mono fun y h12 w713276 => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ w713276)
  have w069535 : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (w568790 (e + k)).mul (hFc.pow k)
  have w708344 : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have w415612 : G e x = 0 := by
    by_contra w713276
    have w000881 : ∀ᶠ y in 𝓝 x, H y ≠ 0 := w069535.eventually_ne (by rw [w708344]; exact w713276)
    obtain ⟨y, hy1, hy2⟩ := (w450980.and_eventually (w000881.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have w192981 : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, w779249] at w415612
      exact one_ne_zero w415612
  have hG : G e = g ⟨e, w192981⟩ := by
    funext y
    simp [G, w192981]
  refine ⟨⟨e, w192981⟩, ?_, ?_⟩
  · rw [← hG]; exact w415612
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem w288468 {α : Type} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : w211555 α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : w524132 T S) (hQ : w662836 S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : w211555 α, w538744 S' S ∧ w524132 T S' ∧ w662836 S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, w750531⟩ := hS
  let w809819 : Fin d → w211555 α := fun i m => (S m).filter (fun x => Q m x i)
  have w857782 : ∀ᶠ m in w947202, 1 ≤ T m := hT.eventually_ge_atTop 1
  have w416322 : ∀ᶠ m in w947202, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in w947202, ∃ i, (S m).card ≤ d * (w809819 i m).card := by
    filter_upwards [hQ, w750531, w857782] with m hm w212918 hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le w212918
    have w713276 : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := w713276
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => w809819 i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (w809819 i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have w400025 : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (w809819 i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ w400025
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in w947202, (S m).card ≤ d * (w809819 i m).card := by
    by_contra hcon
    have w533221 : ∀ i, ¬ ∀ᶠ m in w947202, (S m).card ≤ d * (w809819 i m).card := fun i h => hcon ⟨i, h⟩
    have w264725 : ∀ᶠ m in w947202, ∀ i, ¬ ((S m).card ≤ d * (w809819 i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (w533221 i)
    obtain ⟨m, hm1, w304552⟩ := (hcov.and w264725).exists
    obtain ⟨i, hi⟩ := hm1
    exact w304552 i hi
  refine ⟨i, w809819 i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, w750531, w857782, w416322] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have w860464 : ((S m).card : ℝ) ≤ d * (w809819 i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (w809819 i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (w809819 i m).card := w860464
      _ ≤ T m ^ (η / 2) * (w809819 i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem w534006 : w211692.F.w038151 := by
  intro w600953 w495061 w022103 w134418 w909961 w486440 N ℓ s T hT S π A P f w886819 w694619 w325102 hf w408410
  obtain ⟨w323966, w279737, w004698, w279373, γ, hγ, w188411⟩ := hf
  have w292813 := w186821 T S π w323966 A P w325102 w004698
  have w539986 : w668408 T (w935530 π w323966) S := w292813.2.1
  have w763155 : AnalyticAt ℂ (fun w : (w935530 π w323966).W N => w279737 (w349374 π.r w323966.r π.p w323966.p N w)) 0 := by
    have h0 : AnalyticAt ℂ w279737 (w349374 π.r w323966.r π.p w323966.p N 0) := by rw [map_zero]; exact w279373
    exact h0.comp ((w349374 π.r w323966.r π.p w323966.p N).analyticAt 0)
  obtain ⟨d, c, hc, w759487⟩ := w022103 _ _ _ _ A _
    ⟨w292813.1, fun j => ⟨(w292813.2.2 j).1, (w292813.2.2 j).2.1, (w292813.2.2 j).2.2.1⟩⟩ _ w763155
  have w167635 : w662836 S (fun m x => ∃ i : Fin d, c i ((w935530 π w323966).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((w935530 π w323966).arg m y) ≠ 0) := by
    have e1 := w346028 T hT S (w935530 π w323966) _ w694619 w539986 w759487
    have e2 := w346028 T hT S (w935530 π w323966)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (w935530 π w323966).W N => w279737 (w349374 π.r w323966.r π.p w323966.p N w)) w) w694619 w539986
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        w763155.eventually_analyticAt)
    filter_upwards [e1, e2, w188411, w408410] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨w744895, w086289⟩ := (h2 x hx).self_of_nhds
    have hca := (w448607 (N := N) (w935530 π w323966) m).continuousAt (x := x)
    refine v233583 x (w381933 π P m) d (fun i y => c i ((w935530 π w323966).arg m y))
      (fun y => w279737 (w349374 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy w687878
      have w369416 : ∀ j, P j (π.arg m y) = 0 := w687878
      exact hy fun j => by
        show P j (w578995 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m y)) = 0
        rw [w352974]
        exact w369416 j
    · have w534835 : ∀ᶠ y in 𝓝[w381933 π P m] x,
          f m y = γ m * w279737 (w349374 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, w838850]
      exact hfr.mp (w534835.mono fun y hy w713276 h0 => w713276 (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show w279737 (w349374 π.r w323966.r π.p w323966.p N ((w935530 π w323966).arg m x)) = 0
      rw [w838850]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact w086289.continuousAt.comp hca
    · exact fun i => (w744895 i).continuousAt.comp hca
  obtain ⟨i, S', hsub, w529567, w434639⟩ := w288468 T hT S d _ w886819 w167635
  obtain ⟨S'', w268637, w453680, hres⟩ := w134418 w909961 N ℓ s T hT S' (w935530 π w323966) A _ (c i) w529567
    (w281501 w694619 hsub) (w617239 w292813 hsub) (hc i).1 (hc i).2 w434639
  exact ⟨S'', fun m => (w268637 m).trans (hsub m), w453680, hres⟩

end

end w211692.F.w493309
