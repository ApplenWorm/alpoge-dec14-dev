import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.v843837
open Polynomial Matrix Filter Topology
variable {K W Z ι : Type} [Field K] {v : AbsoluteValue K ℝ} [Fintype W]

theorem v202846 (w173738 : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((w173738 a b).trans (max_le le_rfl h.le)) ?_
  have e := w173738 (a + b) (-b)
  rw [add_neg_cancel_right, v.map_neg] at e
  exact (le_max_iff.1 e).resolve_right (not_le.2 h)

theorem v163401 [IsAlgClosed K] (w173738 : IsNonarchimedean v) (u : W → K) (hu : ∀ i, v (u i) ≤ 1) :
    ∃ c, v c ≤ 1 ∧ ∀ i, v (c - u i) = 1 := by
  classical
  rcases isEmpty_or_nonempty W with e | e
  · exact ⟨1, v.map_one.le, fun i => e.elim i⟩
  have pos : 0 < (∏ i, (X - C (u i)) : K[X]).degree := natDegree_pos_iff_degree_pos.1 (by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (u i)]
    simpa using Fintype.card_pos)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (∏ i, (X - C (u i)) - C 1) (by rw [degree_sub_C pos]; exact pos.ne')
  simp only [IsRoot, eval_sub, eval_prod, eval_X, eval_C, sub_eq_zero] at hc
  have e1 : ∏ i, v (c - u i) = 1 := by rw [← map_prod, hc, map_one]
  have c1 : v c ≤ 1 := by
    by_contra h
    have t : ∀ i, v (c - u i) = v c := fun i => by
      rw [sub_eq_add_neg]
      exact v202846 w173738 (by rw [v.map_neg]; exact (hu i).trans_lt (not_le.1 h))
    simp only [t, Finset.prod_const] at e1
    exact (one_lt_pow₀ (not_le.1 h) (Finset.card_pos.2 Finset.univ_nonempty).ne').ne' e1
  have le : ∀ i, v (c - u i) ≤ 1 := fun i => by
    rw [sub_eq_add_neg]
    exact (w173738 _ _).trans (max_le c1 (by rw [v.map_neg]; exact hu i))
  refine ⟨c, c1, fun i => le_antisymm (le i) ?_⟩
  rw [← e1, ← Finset.mul_prod_erase Finset.univ (fun i => v (c - u i)) (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => le j)

theorem gen [IsAlgClosed K] (w173738 : IsNonarchimedean v) (a b : W → K) :
    ∃ c, ∀ i, v (a i + c * b i) = max (v (a i)) (v (b i)) := by
  obtain ⟨c, c1, hc⟩ := v163401 w173738 (fun i => if v (a i) ≤ v (b i) then -(a i / b i) else 0) fun i => by
    split_ifs with h
    · rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ h (v.nonneg _)
    · rw [map_zero]
      exact zero_le_one
  refine ⟨c, fun i => ?_⟩
  by_cases h : v (a i) ≤ v (b i)
  · by_cases w277002 : b i = 0
    · rw [w277002, mul_zero, add_zero, map_zero, max_eq_left (v.nonneg _)]
    have t := hc i
    rw [if_pos h] at t
    have e : a i + c * b i = (c - -(a i / b i)) * b i := by
      rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ w277002, add_comm]
    rw [e, map_mul, t, one_mul, max_eq_right h]
  · rw [max_eq_left (not_le.1 h).le]
    exact v202846 w173738 (by rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) c1).trans_lt (not_le.1 h))

theorem w350050 {ϖ : K} (h0 : ϖ ≠ 0) (h1 : v ϖ < 1) (a b : W → K) : ∃ ε, ε ≠ 0 ∧ ∀ i, a i ≠ 0 → v (ε * b i) ≤ v (a i) := by
  have e : ∀ i, ∀ᶠ N : ℕ in atTop, a i ≠ 0 → v ϖ ^ N * v (b i) ≤ v (a i) := fun i => by
    by_cases z : a i = 0
    · exact Eventually.of_forall fun _ h => absurd z h
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg ϖ) h1).mul_const (v (b i))
    rw [zero_mul] at t
    exact (t.eventually (eventually_le_nhds (v.pos z))).mono fun _ h _ => h
  obtain ⟨N, hN⟩ := (eventually_all.2 e).exists
  exact ⟨ϖ ^ N, pow_ne_zero _ h0, fun i h => by rw [map_mul, map_pow]; exact hN i h⟩

theorem nz [IsAlgClosed K] (w173738 : IsNonarchimedean v) (V : Submodule K (Z → K)) (pt : W → Z) (h : ∀ w, ∃ f ∈ V, f w ≠ 0) :
    ∃ f ∈ V, ∀ i, f (pt i) ≠ 0 := by
  classical
  have k : ∀ s : Finset W, ∃ f ∈ V, ∀ i ∈ s, f (pt i) ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, V.zero_mem, fun _ m => absurd m (Finset.notMem_empty _)⟩
    | insert j s _ ih =>
      obtain ⟨f, w357546, hf⟩ := ih
      obtain ⟨g, w656176, hg⟩ := h (pt j)
      obtain ⟨c, hc⟩ := gen w173738 (fun i => f (pt i)) fun i => g (pt i)
      refine ⟨f + c • g, V.add_mem w357546 (V.smul_mem c w656176), fun i m => v.pos_iff.1 (lt_of_lt_of_eq ?_ (hc i).symm)⟩
      rcases Finset.mem_insert.1 m with rfl | m
      · exact lt_max_of_lt_right (v.pos hg)
      · exact lt_max_of_lt_left (v.pos (hf i m))
  exact (k Finset.univ).imp fun f t => ⟨t.1, fun i => t.2 i (Finset.mem_univ i)⟩

theorem w570428 (x : Fin 2 → K) : ⨆ i, v (x i) = max (v (x 0)) (v (x 1)) :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) 0) (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) 1))

theorem v638756 {x : Fin 2 → K} (h : x ≠ 0) : 0 < ⨆ i, v (x i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (v.pos hi).trans_le (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i)

theorem w278090 {x y : Fin 2 → K} {N : ℝ} (w314287 : 0 < N) (h : ¬ ∀ i j, v (x i * y j - x j * y i) < N) :
    N ≤ v (x 0 * y 1 - x 1 * y 0) := not_lt.1 fun l => h (Fin.forall_fin_two.2
  ⟨Fin.forall_fin_two.2 ⟨by rwa [sub_self, map_zero], l⟩, Fin.forall_fin_two.2 ⟨by rwa [v.map_sub], by rwa [sub_self, map_zero]⟩⟩)

theorem w370229 [IsAlgClosed K] (w173738 : IsNonarchimedean v) (V : Submodule K (Z → K)) (P P' : Z → Fin 2 → K)
    (hP : ∀ i j, (fun w => P w i * P' w j) ∈ V) (h : ∀ w, ∃ f ∈ V, f w ≠ 0) (pt : W → Z) {ϖ : K} (h0 : ϖ ≠ 0) (h1 : v ϖ < 1) :
    ∃ θ ∈ V, ∃ ξ ∈ V, ∀ i N D, N = (⨆ j, v (P (pt i) j)) * ⨆ j, v (P' (pt i) j) →
      D = v (P (pt i) 0 * P' (pt i) 1 - P (pt i) 1 * P' (pt i) 0) → θ (pt i) ≠ 0 ∧ v ϖ ≤ v (ξ (pt i) / θ (pt i)) ∧
        (D ≤ v ϖ * N → v (ξ (pt i) / θ (pt i)) ≤ v ϖ) ∧ (0 < N → N ≤ D → 1 ≤ v (ξ (pt i) / θ (pt i))) := by
  obtain ⟨c, hc⟩ := gen w173738 (fun i => P (pt i) 0) fun i => P (pt i) 1
  obtain ⟨c', hc'⟩ := gen w173738 (fun i => P' (pt i) 0) fun i => P' (pt i) 1
  obtain ⟨w930615, m0, e0⟩ : ∃ w930615 ∈ V, ∀ i, v (w930615 (pt i)) = (⨆ j, v (P (pt i) j)) * ⨆ j, v (P' (pt i) j) :=
    ⟨_, V.add_mem (V.add_mem (hP 0 0) (V.smul_mem c' (hP 0 1))) (V.smul_mem c (V.add_mem (hP 1 0) (V.smul_mem c' (hP 1 1)))),
      fun i => by
        rw [w570428, w570428, ← hc, ← hc', ← map_mul]
        congr 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring⟩
  obtain ⟨η, m1, e1⟩ := nz w173738 V pt h
  obtain ⟨ε, ε0, e2⟩ := w350050 h0 h1 (fun i => w930615 (pt i)) fun i => η (pt i)
  obtain ⟨θ, w894543, w694113⟩ : ∃ θ ∈ V, ∀ i, v (θ (pt i)) = max (v (w930615 (pt i))) (v (ε * η (pt i))) := by
    obtain ⟨b, hb⟩ := gen w173738 (fun i => w930615 (pt i)) fun i => ε * η (pt i)
    exact ⟨_, V.add_mem m0 (V.smul_mem b (V.smul_mem ε m1)), hb⟩
  obtain ⟨ξ, w258653, w033666⟩ : ∃ ξ ∈ V, ∀ i, v (ξ (pt i)) =
      max (v (P (pt i) 0 * P' (pt i) 1 - P (pt i) 1 * P' (pt i) 0)) (v (ϖ * θ (pt i))) := by
    obtain ⟨b, hb⟩ := gen w173738 (fun i => P (pt i) 0 * P' (pt i) 1 - P (pt i) 1 * P' (pt i) 0) fun i => ϖ * θ (pt i)
    exact ⟨_, V.add_mem (V.sub_mem (hP 0 1) (hP 1 0)) (V.smul_mem b (V.smul_mem ϖ w894543)), hb⟩
  refine ⟨θ, w894543, ξ, w258653, fun i N D hN hD => ?_⟩
  have t0 : 0 < v (θ (pt i)) := lt_of_lt_of_eq (lt_max_of_lt_right (v.pos (mul_ne_zero ε0 (e1 i)))) (w694113 i).symm
  have t1 : v (w930615 (pt i)) = N := (e0 i).trans hN.symm
  have t2 : N ≤ v (θ (pt i)) := by
    rw [w694113, t1]
    exact le_max_left _ _
  rw [map_div₀, le_div_iff₀ t0, le_div_iff₀ t0, div_le_iff₀ t0, w033666, ← hD, map_mul, one_mul]
  refine ⟨v.pos_iff.1 t0, le_max_right _ _, fun l => max_le (l.trans (mul_le_mul_of_nonneg_left t2 (v.nonneg _))) le_rfl,
    fun w314287 l => le_max_of_le_left (le_trans ?_ l)⟩
  rw [w694113, max_eq_left (e2 i (v.pos_iff.1 (w314287.trans_eq t1.symm))), t1]

def v688623 (e : ℕ) (y : Z → ι → K) : Submodule K (Z → K) := .span K (Set.range fun (w : Fin e → ι) z => ∏ s, y z (w s))

theorem w318516 {a b : ℕ} {y : Z → ι → K} {f g : Z → K} (hf : f ∈ v688623 a y) (hg : g ∈ v688623 b y) : f * g ∈ v688623 (a + b) y := by
  have h := Submodule.mul_mem_mul hf hg
  rw [v688623, v688623, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
  exact ⟨Fin.append w w', funext fun z => by simp [Fin.prod_univ_add]⟩

theorem w252397 {t : ℕ} {y : Z → ι → K} {f : Z → K} (hf : f ∈ v688623 t y) (a : ℕ) : f ^ a ∈ v688623 (a * t) y := by
  induction a with
  | zero =>
    rw [zero_mul, pow_zero]
    exact Submodule.subset_span ⟨Fin.elim0, funext fun z => by simp⟩
  | succ a ih =>
    rw [pow_succ, add_mul, one_mul]
    exact w318516 ih hf

theorem w088295 {y : Z → ι → K} (h : ∀ w, y w ≠ 0) (e : ℕ) (w : Z) : ∃ f ∈ v688623 e y, f w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h w)
  exact ⟨_, Submodule.subset_span ⟨fun _ => i, rfl⟩, Finset.prod_ne_zero_iff.2 fun _ _ => hi⟩

theorem v072991 [Fintype ι] (k : ℕ) (y : Z → ι → K) (S : Set Z) : ∃ H : Fin (Module.finrank K (v688623 k fun z : S => y z)) → Z → K,
    (∀ j, H j ∈ v688623 k y) ∧ ∀ c : _ → K, (∀ w ∈ S, (∑ j, c j • H j) w = 0) → c = 0 := by
  have : FiniteDimensional K (v688623 k fun z : S => y z) := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have e : (v688623 k fun z : S => y z) ≤ (v688623 k y).map (LinearMap.funLeft K K Subtype.val) :=
    Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact ⟨_, Submodule.subset_span ⟨w, rfl⟩, rfl⟩)
  have b := Module.finBasis K (v688623 k fun z : S => y z)
  choose H h1 h2 using fun j => e (b j).2
  refine ⟨H, h1, fun c h => funext (Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext (funext fun w => ?_)))⟩
  have t := h w w.2
  simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul, ← h2] at t ⊢
  exact t

theorem w938532 {r : ℕ} {β : ℝ} (w277002 : 0 ≤ β) (w747348 : β ≤ 1) {l : Fin r → ℝ} {I : Finset (Fin r)} (h : ∀ i, β ≤ l i)
    (h' : ∀ i ∈ I, 1 ≤ l i) (J : Finset (Fin r)) : β ^ (r - I.card) ≤ ∏ i ∈ J, l i := by
  have c : (J \ I).card ≤ r - I.card := (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ J) subset_rfl)).trans_eq
    (by rw [Finset.card_univ_diff, Fintype.card_fin])
  have a1 : ∏ _i ∈ J ∩ I, (1 : ℝ) ≤ ∏ i ∈ J ∩ I, l i :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i m => h' i (Finset.mem_inter.1 m).2
  have a2 : ∏ _i ∈ J \ I, β ≤ ∏ i ∈ J \ I, l i := Finset.prod_le_prod₀ (fun _ _ => w277002) fun i _ => h i
  rw [Finset.prod_const_one] at a1
  rw [Finset.prod_const] at a2
  rw [← Finset.prod_inter_mul_prod_diff J I]
  exact ((pow_le_pow_of_le_one w277002 w747348 c).trans a2).trans (le_mul_of_one_le_left ((pow_nonneg w277002 _).trans a2) a1)

theorem w369847 [Fintype ι] {y : Z → ι → K} {S : Set Z} {r k e : ℕ} {g : Fin r → Z → K} {z : Fin r → Z} {θ ξ : Z → K}
    (w253539 : ∀ w, y w ≠ 0) (hz : ∀ i, z i ∈ S ∧ θ (z i) ≠ 0) (d : (of fun i l => g l (z i)).det ≠ 0)
    (sp : ∀ f ∈ v688623 (k + e) y, ∃ c : Fin r → K, ∀ w ∈ S, f w = ∑ l, c l * g l w) (hθ : θ ∈ v688623 e y) (hξ : ξ ∈ v688623 e y) :
    ∃ M T : Matrix (Fin r) (Fin (Module.finrank K (v688623 k fun z : S => y z))) K, Function.Injective T.mulVec ∧
      ∀ u : Fin r → Z, (∀ i, u i ∈ S ∧ θ (u i) ≠ 0) →
        (of fun i l => g l (u i)) * M = diagonal (fun i => ξ (u i) / θ (u i)) * (of fun i l => g l (u i)) * T := by
  obtain ⟨H, w954675, w573637⟩ := v072991 k y S
  choose M hM using fun j => sp _ (w318516 (w954675 j) hξ)
  choose T hT using fun j => sp _ (w318516 (w954675 j) hθ)
  refine ⟨of fun l j => M j l, of fun l j => T j l, (injective_iff_map_eq_zero (of fun l j => T j l).mulVecLin).2 fun c hc =>
    w573637 c fun w hw => ?_, fun u hu => Matrix.ext fun i j => ?_⟩
  · have c0 : ∀ l, ∑ j, T j l * c j = 0 := congrFun hc
    have w400965 : ∀ i, (∑ j, c j • H j) (z i) = 0 := fun i => (mul_eq_zero.1 (by
      have t : ∀ j, c j * H j (z i) * θ (z i) = ∑ l, T j l * c j * g l (z i) := fun j => by
        have s : H j (z i) * θ (z i) = _ := hT j _ (hz i).1
        rw [mul_assoc, s, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, t]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, c0, zero_mul, Finset.sum_const_zero])).resolve_right (hz i).2
    have w141995 : (∑ j, c j • H j) ∈ v688623 k y := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w954675 j)
    generalize (∑ j, c j • H j) = G at w400965 w141995
    obtain ⟨m, mm, m0⟩ := w088295 w253539 e w
    obtain ⟨b, hb⟩ := sp _ (w318516 w141995 mm)
    have w277002 : b = 0 := Matrix.eq_zero_of_mulVec_eq_zero d (funext fun i => by
      have s : G (z i) * m (z i) = _ := hb _ (hz i).1
      rw [w400965, zero_mul] at s
      exact (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans s.symm)
    have s : G w * m w = _ := hb w hw
    simp only [w277002, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at s
    exact (mul_eq_zero.1 s).resolve_right m0
  · have s1 : H j (u i) * ξ (u i) = _ := hM j _ (hu i).1
    have s2 : H j (u i) * θ (u i) = _ := hT j _ (hu i).1
    rw [Matrix.mul_assoc, diagonal_mul, mul_apply, mul_apply]
    simp only [of_apply, mul_comm (g _ (u i))]
    rw [← s1, ← s2, mul_left_comm, div_mul_cancel₀ _ (hu i).2]

end w249175.v843837
