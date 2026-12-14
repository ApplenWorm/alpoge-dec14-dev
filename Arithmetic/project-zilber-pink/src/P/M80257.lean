import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w072278

noncomputable section

open Filter Topology Polynomial

def w297674 (d : ℕ) (c : Fin d → ℂ) : ℂ[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem w388401 (d : ℕ) (c : Fin d → ℂ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ d : ℂ[X]).degree := by
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

theorem w481512 (d : ℕ) (c : Fin d → ℂ) : (w297674 d c).Monic :=
  (monic_X_pow d).add_of_left (w388401 d c)

theorem w235822 (d : ℕ) (c : Fin d → ℂ) : (w297674 d c).natDegree = d := by
  unfold w297674
  rw [natDegree_add_eq_left_of_degree_lt (w388401 d c), natDegree_X_pow]

theorem w030618 (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    (w297674 d c).eval z = z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) := by
  simp [w297674, eval_finsetSum]

def w824174 (d : ℕ) (c : Fin d → ℂ) : Finset ℂ := (w297674 d c).roots.toFinset

theorem w407652 (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    z ∈ w824174 d c ↔ z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) = 0 := by
  rw [w824174, Multiset.mem_toFinset, mem_roots (w481512 d c).ne_zero, IsRoot, w030618]

theorem w957191 (d : ℕ) (c : Fin d → ℂ) : (w824174 d c).card ≤ d :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (w235822 d c).le)

theorem w705485 (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (s : Multiset ℂ) :
    (∀ a ∈ s, δ ≤ ‖z - a‖) → δ ^ Multiset.card s ≤ ‖(s.map fun a => z - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    calc δ ^ Multiset.card s * δ ≤ ‖(s.map fun a => z - a).prod‖ * ‖z - a‖ :=
          mul_le_mul h2 h1 hδ (norm_nonneg _)
      _ = ‖z - a‖ * ‖(s.map fun a => z - a).prod‖ := mul_comm _ _

theorem w697409 (d : ℕ) (hd : 1 ≤ d) (c : Fin d → ℂ) (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ‖(w297674 d c).eval z‖ ≤ δ ^ d) : ∃ ρ ∈ w824174 d c, ‖z - ρ‖ ≤ δ := by
  classical
  have hm := w481512 d c
  have hcard : Multiset.card (w297674 d c).roots = (w297674 d c).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have w713276 : (w824174 d c).Nonempty := by
    rw [w824174, Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero, w235822] at hcard
    omega
  obtain ⟨ρ, hρ, w159613⟩ := Finset.exists_min_image (w824174 d c) (fun a => ‖z - a‖) w713276
  refine ⟨ρ, hρ, ?_⟩
  have w728137 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  have w000881 : (w297674 d c).eval z = ((w297674 d c).roots.map fun a => z - a).prod := by
    conv_lhs => rw [← w728137]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have w112245 := w705485 z ‖z - ρ‖ (norm_nonneg _) (w297674 d c).roots
    (fun a ha => w159613 a (Multiset.mem_toFinset.mpr ha))
  rw [hcard, w235822, ← w000881] at w112245
  exact le_of_pow_le_pow_left₀ (by omega) hδ (w112245.trans h)

def w236753 (T : ℕ → ℝ) (ρ : ℕ → ℝ) : Prop := ∀ C : ℝ, ∀ᶠ m in w947202, ρ m ≤ T m ^ (-C)

theorem w024301 {T k C : ℝ} (hT : 0 < T) (hk : k ≤ T) : k * T ^ (-(C + 1)) ≤ T ^ (-C) := by
  calc k * T ^ (-(C + 1)) ≤ T * T ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hT.le _)
    _ = T ^ (-C) := by
        rw [show -C = 1 + -(C + 1) by ring, Real.rpow_add hT, Real.rpow_one]

theorem w087872 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {ρ : ℕ → ℝ} (hρ : w236753 T ρ)
    (k : ℝ) (hk : 0 ≤ k) : w236753 T (fun m => k * ρ m) := by
  intro C
  filter_upwards [hρ (C + 1), hT.eventually_ge_atTop (max k 1)] with m h1 h2
  have w404670 : 0 < T m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2)
  exact (mul_le_mul_of_nonneg_left h1 hk).trans (w024301 w404670 ((le_max_left _ _).trans h2))

theorem w852698 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {ρ σ : ℕ → ℝ} (hρ : w236753 T ρ) (hσ : w236753 T σ) :
    w236753 T (fun m => ρ m + σ m) := by
  intro C
  filter_upwards [hρ (C + 1), hσ (C + 1), hT.eventually_ge_atTop 2] with m h1 h2 h3
  have w404670 : 0 < T m := by linarith
  have := w024301 (C := C) w404670 h3
  linarith

theorem w770359 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) : w236753 T (fun _ => 0) := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m h
  exact Real.rpow_nonneg h _

theorem w895108 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {ι : Type} (s : Finset ι)
    (ρ : ι → ℕ → ℝ) (h : ∀ i ∈ s, w236753 T (ρ i)) : w236753 T (fun m => ∑ i ∈ s, ρ i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w770359 hT
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact w852698 hT (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w327892 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {ρ : ℕ → ℝ} (hρ : w236753 T ρ)
    (h0 : ∀ m, 0 ≤ ρ m) (a : ℝ) (ha : 0 < a) : w236753 T (fun m => ρ m ^ a) := by
  intro C
  filter_upwards [hρ (C / a), hT.eventually_ge_atTop 0] with m h1 h2
  calc ρ m ^ a ≤ (T m ^ (-(C / a))) ^ a := Real.rpow_le_rpow (h0 m) h1 ha.le
    _ = T m ^ (-C) := by
        rw [← Real.rpow_mul h2]
        congr 1
        field_simp

theorem w634020 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m in w947202, T m ^ (-a) < ε :=
  ((tendsto_rpow_neg_atTop ha).comp hT).eventually (gt_mem_nhds hε)

theorem w122219 {N ℓ s : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} {π : w478944 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : w184553 T S s π A P) : w398255 A P :=
  ⟨h.1, fun j => ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1⟩⟩

theorem w922850 {N : ℕ} (u : Fin N → ℂ) : w580284 N u = 0 := by
  funext i
  simp [w580284, i.isLt]

theorem w669793 {r p N : ℕ} (j : Fin N) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 j) 0 :=
  ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
    (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0

theorem w199063 (hF : w849782) {N ℓ : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} {π : w478944 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin N → π.W N → ℂ}
    (h : w184553 T S N π A P) :
    ∃ (d : Fin N → ℕ) (c : ∀ j, Fin (d j) → π.W N → ℂ), (∀ j i, AnalyticAt ℂ (c j i) 0) ∧
      ∀ᶠ w in 𝓝 (0 : π.W N), (∀ j, P j w = 0) → ∀ j,
        w.2.2 j ^ d j + ∑ i, c j i (w.1, w.2.1, 0) * w.2.2 j ^ (i : ℕ) = 0 := by
  choose d c hc w000881 using fun j : Fin N =>
    hF π.r π.p N N A P (w122219 h) (fun w => w.2.2 j) (w669793 j)
  refine ⟨d, c, fun j i => (hc j i).1, ?_⟩
  filter_upwards [Filter.eventually_all.2 w000881,
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => (hc j i).2] with w h1 h2 hP j
  have e : ∀ i, c j i w = c j i (w.1, w.2.1, 0) := fun i => by
    have := h2 j i
    simp only [w922850, map_zero] at this
    exact this
  have := h1 j hP
  rw [Finset.sum_congr rfl (fun i _ => by rw [e i])] at this
  exact this

theorem w753722 {N ℓ s : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} {π : w478944 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : w184553 T S s π A P) : w662836 S (fun m x => ∀ j, P j (π.arg m x) = 0) :=
  (Filter.eventually_all.2 fun j => (h.2.2 j).2.2.2).mono fun _ hm x hx j => (hm j x hx).1

theorem w077567 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ} {π : w478944 ℓ}
    (hB : Base T S) (hA : w668408 T π S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in w947202, ∀ x ∈ S m, ‖π.arg m x‖ < ε := by
  obtain ⟨η, hη, hb⟩ := hB
  filter_upwards [Metric.tendsto_nhds.mp π.w378891 ε hε, hb, hA 1, w634020 hT hη hε,
    w634020 hT one_pos hε] with m h1 h2 h3 h4 h5 x hx
  rw [w478944.arg, Prod.norm_def, Prod.norm_def]
  rw [dist_zero_right] at h1
  exact max_lt h1 (max_lt ((h3 x hx).trans_lt h5) ((h2 x hx).trans_lt h4))

theorem w657835 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) : ‖((a, b, (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))

theorem w051659 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) :
    ‖((a, (0 : β), (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max (norm_nonneg _) (norm_nonneg _))

theorem w891749 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) :
    dist ((a, (0 : β), (0 : γ)) : α × β × γ) (a, b, 0) = ‖b‖ := by
  rw [dist_eq_norm]
  simp [Prod.norm_def]

theorem w830651 (hF : w849782) : w323795 := by
  intro _ N ℓ T hT S π A P hℓ w886819 w694619 w325102
  subst hℓ
  obtain ⟨d, c, -, w000881⟩ := w199063 hF w325102
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp w000881
  obtain ⟨η, hη, w619423⟩ := w886819
  have hK : ∀ᶠ m in w947202, ((S m).card : ℝ) ≤ ∏ j, (d j : ℝ) := by
    filter_upwards [w077567 hT w694619 w325102.2.1 hε, w753722 w325102] with m h1 h2
    let R : Fin N → Finset ℂ := fun j => w824174 (d j) (fun i => c j i (π.lam m, π.v885041 m 0, 0))
    have hmaps : ∀ x ∈ S m, x.1 ∈ Fintype.piFinset R := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro j
      have hx2 : x.2 = 0 := Subsingleton.elim _ _
      have := hball (y := π.arg m x) (by rw [dist_zero_right]; exact h1 x hx) (h2 x hx) j
      simp only [R, w407652]
      simpa [w478944.arg, hx2] using this
    have hinj : Set.InjOn Prod.fst (S m : Set (X N 0)) :=
      fun x _ y _ h => Prod.ext h (Subsingleton.elim _ _)
    have h3 : (S m).card ≤ ∏ j, d j := by
      refine (Finset.card_le_card_of_injOn Prod.fst (fun x hx => hmaps x hx) hinj).trans ?_
      rw [Fintype.card_piFinset]
      exact Finset.prod_le_prod' fun j _ => w957191 _ _
    exact_mod_cast h3
  have w181869 := ((tendsto_rpow_atTop hη).comp hT).eventually_gt_atTop (∏ j, (d j : ℝ))
  obtain ⟨m, h1, h2, h3⟩ := (w619423.and (hK.and w181869)).exists
  simp only [Function.comp] at h3
  linarith

theorem w863500 (d : ℕ) (w032096 w246440 : Fin d → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (w759487 : z ^ d + ∑ i, w032096 i * z ^ (i : ℕ) = 0) (L : ℝ) (hL : ∀ i, ‖w246440 i - w032096 i‖ ≤ L) :
    ‖(w297674 d w246440).eval z‖ ≤ d * L := by
  rw [w030618]
  have e1 : z ^ d + ∑ i, w246440 i * z ^ (i : ℕ) = ∑ i, (w246440 i - w032096 i) * z ^ (i : ℕ) := by
    calc z ^ d + ∑ i, w246440 i * z ^ (i : ℕ)
        = (z ^ d + ∑ i, w246440 i * z ^ (i : ℕ)) - (z ^ d + ∑ i, w032096 i * z ^ (i : ℕ)) := by
          rw [w759487, sub_zero]
      _ = ∑ i, (w246440 i - w032096 i) * z ^ (i : ℕ) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          simp [sub_mul]
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(w246440 i - w032096 i) * z ^ (i : ℕ)‖ ≤ ∑ _i : Fin d, L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        calc ‖w246440 i - w032096 i‖ * ‖z‖ ^ (i : ℕ) ≤ L * 1 :=
              mul_le_mul (hL i) (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
                ((norm_nonneg _).trans (hL i))
          _ = L := mul_one L
    _ = d * L := by simp


theorem w286605 {α : Type} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) (S : ℕ → Finset α)
    (f : ℕ → α → ℝ) (hf : ∀ m x, 0 ≤ f m x)
    (h : ∀ C : ℝ, ∀ᶠ m in w947202, ∀ x ∈ S m, f m x ≤ T m ^ (-C)) :
    ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ (∀ m, ∀ x ∈ S m, f m x ≤ e m) ∧ w236753 T e := by
  classical
  refine ⟨fun m => if hS : (S m).Nonempty then (S m).sup' hS (f m) else 0, fun m => ?_,
    fun m x hx => ?_, fun C => ?_⟩
  · dsimp only
    split_ifs with hS
    · obtain ⟨x, hx⟩ := hS
      exact (hf m x).trans (Finset.le_sup' (f m) hx)
    · exact le_rfl
  · dsimp only
    rw [dif_pos ⟨x, hx⟩]
    exact Finset.le_sup' (f m) hx
  · filter_upwards [h C, hT.eventually_ge_atTop 0] with m hm h0
    split_ifs with hS
    · exact Finset.sup'_le hS _ fun x hx => hm x hx
    · exact Real.rpow_nonneg h0 _

theorem v200100 {N : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) (d : Fin N → ℕ) (w613442 : ℝ)
    (w943979 : 0 ≤ w613442) (e : ℕ → ℝ) (he0 : ∀ m, 0 ≤ e m) (w170524 : w236753 T e) :
    ∃ ρ : ℕ → ℝ, w236753 T ρ ∧ (∀ m, 0 ≤ ρ m) ∧
      ∀ j m, 1 ≤ d j → ((d j : ℝ) * w613442 * e m) ^ (1 / (d j : ℝ)) ≤ ρ m := by
  have hnn : ∀ (k : ℕ) m, 0 ≤ (k : ℝ) * w613442 * e m := fun k m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w943979) (he0 m)
  refine ⟨fun m => ∑ j, (((max (d j) 1 : ℕ) : ℝ) * w613442 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)),
    ?_, fun m => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hnn _ m) _, fun j m hd => ?_⟩
  · refine w895108 hT _ _ fun j _ => w327892 hT
      (w087872 hT w170524 _ (mul_nonneg (Nat.cast_nonneg _) w943979))
      (fun m => hnn _ m) _ (by positivity)
  · have h1 := Finset.single_le_sum
      (f := fun j => (((max (d j) 1 : ℕ) : ℝ) * w613442 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)))
      (fun j _ => Real.rpow_nonneg (hnn _ m) _) (Finset.mem_univ j)
    simp only [max_eq_left hd] at h1
    exact h1

theorem w773829 {N ℓ : ℕ} (S : Finset (X N ℓ)) (R : Fin N → Finset ℂ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (K0 : ℝ) (hcard : ((Fintype.piFinset R).card : ℝ) ≤ K0)
    (PP : ∀ x ∈ S, ∀ j, ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ) :
    ∃ F ⊆ S, (S.card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ := by
  classical
  let g : X N ℓ → Fin N → ℂ := fun x j =>
    if h : ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ then h.choose else 0
  have hg : ∀ x ∈ S, ∀ j, g x j ∈ R j ∧ ‖x.1 j - g x j‖ ≤ ρ := fun x hx j => by
    simp only [g, dif_pos (PP x hx j)]
    exact (PP x hx j).choose_spec
  have hmaps : ∀ x ∈ S, g x ∈ Fintype.piFinset R := fun x hx => by
    rw [Fintype.mem_piFinset]; exact fun j => (hg x hx j).1
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨∅, Finset.empty_subset _, by simp [hS], 0, by simp⟩
  · obtain ⟨x0, hx0⟩ := hS
    have ht : (Fintype.piFinset R).Nonempty := ⟨g x0, hmaps x0 hx0⟩
    obtain ⟨w253539, -, hy0⟩ := Finset.exists_max_image (Fintype.piFinset R)
      (fun y => (S.filter fun x => g x = y).card) ht
    refine ⟨S.filter fun x => g x = w253539, Finset.filter_subset _ _, ?_, w253539, ?_⟩
    · have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := S) (t := Fintype.piFinset R)
        (fun x hx => hmaps x hx)
      have hle : S.card ≤ (Fintype.piFinset R).card * (S.filter fun x => g x = w253539).card := by
        rw [hsum]
        calc ∑ b ∈ Fintype.piFinset R, (S.filter fun x => g x = b).card
            ≤ ∑ _b ∈ Fintype.piFinset R, (S.filter fun x => g x = w253539).card :=
              Finset.sum_le_sum hy0
          _ = (Fintype.piFinset R).card * (S.filter fun x => g x = w253539).card := by simp
      have hle' : (S.card : ℝ) ≤
          ((Fintype.piFinset R).card : ℝ) * (S.filter fun x => g x = w253539).card := by
        exact_mod_cast hle
      exact hle'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [pi_norm_le_iff_of_nonneg hρ]
      intro j
      have := (hg x hx.1 j).2
      rw [hx.2] at this
      simpa using this

theorem v259702 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) (w886819 : w524132 T S)
    (K0 : ℝ) (hK0 : 0 ≤ K0) (ρ : ℕ → ℝ) (w912411 : w236753 T ρ)
    (w864562 : ∀ᶠ m in w947202, ∃ F ⊆ S m, ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧
      ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m) :
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧
      ∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C) := by
  classical
  let w767388 : ℕ → Finset (X N ℓ) → Prop := fun m F => F ⊆ S m ∧
    ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m
  have hG : ∀ᶠ m in w947202, ∃ F, w767388 m F :=
    w864562.mono fun m ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, h3⟩
  let S' : v623521 N ℓ := fun m => if h : ∃ F, w767388 m F then h.choose else ∅
  refine ⟨S', fun m => ?_, ?_, fun C => ?_⟩
  · simp only [S']
    split_ifs with h
    · exact h.choose_spec.1
    · exact Finset.empty_subset _
  · obtain ⟨η, hη, w619423⟩ := w886819
    refine ⟨η / 2, by positivity, ?_⟩
    filter_upwards [w619423, hG, hT.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (half_pos hη)).comp hT).eventually_ge_atTop (K0 + 1)] with m h1 h2 h3 h4
    simp only [Function.comp] at h4
    have hS' : S' m = h2.choose := dif_pos h2
    obtain ⟨-, hcard, -⟩ := h2.choose_spec
    rw [hS']
    have hsplit : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
      rw [← Real.rpow_add h3]; ring_nf
    have hpos : 0 < K0 + 1 := by linarith
    have h5 : T m ^ (η / 2) * (K0 + 1) ≤ (h2.choose.card : ℝ) * (K0 + 1) := by
      calc T m ^ (η / 2) * (K0 + 1) ≤ T m ^ (η / 2) * T m ^ (η / 2) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h3.le _)
        _ = T m ^ η := hsplit.symm
        _ ≤ (S m).card := h1
        _ ≤ (K0 + 1) * h2.choose.card := hcard
        _ = (h2.choose.card : ℝ) * (K0 + 1) := mul_comm _ _
    exact le_of_mul_le_mul_right h5 hpos
  · filter_upwards [w912411 C] with m hm
    by_cases h : ∃ F, w767388 m F
    · obtain ⟨w, hw⟩ := h.choose_spec.2.2
      refine ⟨w, fun x hx => ?_⟩
      have hx' : x ∈ h.choose := by simpa only [S', dif_pos h] using hx
      exact (hw x hx').trans hm
    · refine ⟨0, fun x hx => ?_⟩
      simp [S', dif_neg h] at hx

theorem w255765 (hF : w849782) : w649542 := by
  classical
  intro _ N ℓ T hT S π A P w886819 w694619 w325102
  obtain ⟨d, c, hc, w000881⟩ := w199063 hF w325102
  have hlip : ∀ j i, ∃ K : NNReal, ∃ U ∈ 𝓝 (0 : π.W N), LipschitzOnWith K (c j i) U :=
    fun j i => ((hc j i).contDiffAt (n := 1)).exists_lipschitzOnWith
  choose K U hU hL using hlip
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.mp
    (w000881.and (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => hU j i))
  obtain ⟨w613442, w943979, w182131⟩ : ∃ w613442 : ℝ, 0 ≤ w613442 ∧ ∀ j i, (K j i : ℝ) ≤ w613442 :=
    ⟨∑ j, ∑ i, (K j i : ℝ), by positivity, fun j i =>
      (Finset.single_le_sum (f := fun i => (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ j))⟩
  obtain ⟨e, he0, w133590, w170524⟩ := w286605 hT S (fun m x => ‖π.v885041 m x.2‖)
    (fun _ _ => norm_nonneg _) w325102.2.1
  obtain ⟨ρ, w912411, w401770, w796974⟩ := v200100 hT d w613442 w943979 e he0 w170524
  let R : Fin N → ℕ → Finset ℂ := fun j m => w824174 (d j) (fun i => c j i (π.lam m, 0, 0))
  have key : ∀ m, ∀ x ∈ S m, ‖π.arg m x‖ < min ε0 1 → (∀ j, P j (π.arg m x) = 0) →
      ∀ j, ∃ r ∈ R j m, ‖x.1 j - r‖ ≤ ρ m := by
    intro m x hx hxa hP j
    have hnorm : ‖π.arg m x‖ = ‖((π.lam m, π.v885041 m x.2, x.1) : π.W N)‖ := rfl
    have ha : dist (π.arg m x) 0 < ε0 := by
      rw [dist_zero_right]; exact hxa.trans_le (min_le_left _ _)
    have w759487 := (hball ha).1 hP j
    simp only [w478944.arg] at w759487
    have hlt : ‖π.arg m x‖ < ε0 := hxa.trans_le (min_le_left _ _)
    have hn1 : ‖((π.lam m, π.v885041 m x.2, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((w657835 _ _ _).trans_eq hnorm.symm) hlt
    have hn2 : ‖((π.lam m, 0, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((w051659 _ (π.v885041 m x.2) x.1).trans_eq hnorm.symm) hlt
    have ha' : ∀ i, ((π.lam m, π.v885041 m x.2, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, π.v885041 m x.2, 0) : π.W N)) (by rw [dist_zero_right]; exact hn1)).2 j i
      exact h
    have hb : ∀ i, ((π.lam m, 0, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, 0, 0) : π.W N)) (by rw [dist_zero_right]; exact hn2)).2 j i
      exact h
    have hz : ‖x.1 j‖ ≤ 1 := by
      have h1 : ‖x.1‖ ≤ ‖π.arg m x‖ := by
        rw [hnorm, Prod.norm_def, Prod.norm_def]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact (norm_le_pi_norm x.1 j).trans (h1.trans (hxa.le.trans (min_le_right _ _)))
    rcases Nat.eq_zero_or_pos (d j) with h0 | hd
    · exfalso
      have hs : ∑ i : Fin (d j), c j i (π.lam m, π.v885041 m x.2, 0) * x.1 j ^ (i : ℕ) = 0 := by
        have : IsEmpty (Fin (d j)) := by rw [h0]; infer_instance
        exact Finset.sum_of_isEmpty _
      rw [hs, add_zero, h0, pow_zero] at w759487
      exact one_ne_zero w759487
    · have hest := w863500 (d j) (fun i => c j i (π.lam m, π.v885041 m x.2, 0))
        (fun i => c j i (π.lam m, 0, 0)) (x.1 j) hz w759487 (w613442 * e m) (fun i => by
          rw [← dist_eq_norm]
          refine ((hL j i).dist_le_mul _ (hb i) _ (ha' i)).trans ?_
          rw [w891749]
          exact mul_le_mul (w182131 j i) (w133590 m x hx) (norm_nonneg _) w943979)
      have w522544 : 0 ≤ (d j : ℝ) * w613442 * e m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w943979) (he0 m)
      have hδ : (((d j : ℝ) * w613442 * e m) ^ (1 / (d j : ℝ))) ^ (d j) = (d j : ℝ) * w613442 * e m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul w522544]
        have : (1 / (d j : ℝ)) * (d j : ℝ) = 1 := by
          have : (d j : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          field_simp
        rw [this, Real.rpow_one]
      obtain ⟨r, hr, hdist⟩ := w697409 (d j) hd _ (x.1 j) _
        (Real.rpow_nonneg w522544 _) (by rw [hδ]; linarith [hest])
      exact ⟨r, hr, hdist.trans (w796974 j m hd)⟩
  have hK0 : (0 : ℝ) ≤ ∏ j, (d j : ℝ) := by positivity
  refine v259702 hT S w886819 _ hK0 ρ w912411 ?_
  filter_upwards [w077567 hT w694619 w325102.2.1 (lt_min hε0 one_pos), w753722 w325102] with m h1 h2
  refine w773829 (S m) (fun j => R j m) (ρ m) (w401770 m) _ ?_
    (fun x hx => key m x hx (h1 x hx) (h2 x hx))
  have : (Fintype.piFinset fun j => R j m).card ≤ ∏ j, d j := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun j _ => w957191 _ _
  exact_mod_cast this

end

end w211692.F.w072278
