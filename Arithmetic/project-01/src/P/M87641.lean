import P.M63090
set_option autoImplicit false

open Filter Topology Finset
namespace w341306.w776185
namespace w255218
theorem conv {I : Type} (a : ℕ → I → ℝ) (s : ℕ → ℝ) (w : I → ℝ) {C : ℝ} (a0 : ∀ k α, 0 ≤ a k α) (hs : ∀ k, HasSum (a k) (s k))
    (t : ∀ α, Tendsto (a · α) atTop (𝓝 0)) (b : ∀ k F, ∑ α ∈ F, w α * a k α ≤ C) (hw : ∀ m : ℕ, ∃ F : Finset I, ∀ α ∉ F, m ≤ w α) : Tendsto s atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun x l => .of_forall fun k => l.trans_le ((hs k).nonneg (a0 k)), fun ε e => ?_⟩
  obtain ⟨m, hm, m0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨G, hG⟩ := hw m
  have q := (tendsto_finsetSum G fun α _ => t α).add_const (C / m)
  rw [sum_const_zero, zero_add] at q
  refine (q.eventually (gt_mem_nhds hm)).mono fun k l => (hasSum_le_of_sum_le (hs k) fun F => ?_).trans_lt l
  rw [← sum_inter_add_sum_sdiff F G]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right fun α _ _ => a0 k α) ((le_div_iff₀' (Nat.cast_pos.2 m0)).2 (le_trans ?_ (b k (F \ G))))
  rw [mul_sum]
  exact sum_le_sum fun α h => mul_le_mul_of_nonneg_right (hG α (mem_sdiff.1 h).2) (a0 k α)
variable {ι V S : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {co : S →ₗ[ℂ] (ι → ℕ) → V}
  (hn : ∀ u, HasSum (fun α => ‖co u α‖ ^ 2) (‖u‖ ^ 2))
include hn
omit [Fintype ι] [DecidableEq ι] in
theorem v665726 {u : S} {B : ℝ} (h : ‖u‖ ≤ B) (F : Finset (ι → ℕ)) : ∑ α ∈ F, ‖co u α‖ ^ 2 ≤ B ^ 2 :=
  (sum_le_hasSum F (fun _ _ => sq_nonneg _) (hn u)).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
theorem v122109 {c : Module.End ℂ S} {i : ι} (w807418 : ∀ u α, co (c u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)) (j : ℕ) (u : ℕ → S)
    (h : ∀ l : ℕ, ∃ B, ∀ k, ‖(c ^ l) (u k)‖ ≤ B) : ∃ B, ∀ k (F : Finset (ι → ℕ)), ∑ α ∈ F, (1 + α i : ℝ) ^ j * ‖co (u k) α‖ ^ 2 ≤ B := by
  induction j generalizing u with
  | zero => exact (h 0).elim fun B b => ⟨B ^ 2, fun k F => by simpa using v665726 hn (b k) F⟩
  | succ j ih =>
    obtain ⟨B, b⟩ := h 0
    obtain ⟨B', b'⟩ := ih (fun k => c (u k)) fun l => h (l + 1)
    refine ⟨B ^ 2 + 2 ^ (j + 1) * B', fun k F => ?_⟩
    have e (β : ι → ℕ) (m : β ∈ F.filter fun β => ¬ β i = 0) : β - Pi.single i 1 + Pi.single i 1 = β :=
      funext fun l => Nat.sub_add_cancel (by
        rw [Pi.single_apply]
        split_ifs with q
        exacts [q ▸ Nat.pos_of_ne_zero (mem_filter.1 m).2, Nat.zero_le _])
    rw [← sum_filter_add_sum_filter_not F fun β => β i = 0]
    refine add_le_add (le_trans (sum_congr rfl fun β m => by simp [(mem_filter.1 m).2]).le (v665726 hn (b k) _))
      (le_trans ?_ (mul_le_mul_of_nonneg_left (b' k ((F.filter fun β => ¬ β i = 0).image (· - Pi.single i 1))) (by positivity)))
    rw [sum_image fun β m β' m' q => by rw [← e β m, ← e β' m']; exact congrArg (· + _) q, mul_sum]
    refine sum_le_sum fun β m => ?_
    have q : (β i : ℝ) = (β - Pi.single i 1 : ι → ℕ) i + 1 := by exact_mod_cast (congrFun (e β m) i).symm.trans (by simp)
    rw [w807418, e β m, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), add_comm _ (1 : ℝ), ← mul_assoc (_ ^ j), ← pow_succ, ← mul_assoc, ← mul_pow, q]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) ((β - Pi.single i 1 : ι → ℕ) i)]
theorem v044035 [FiniteDimensional ℂ V] {c : ι → Module.End ℂ S} (w807418 : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1))
    (w510753 : ∀ f : (ι → ℕ) → V, (∀ j : ℕ, Summable fun α => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2) → ∃ u, co u = f) (u : ℕ → S) {B : ℝ} (b : ∀ k, ‖u k‖ ≤ B)
    (h : ∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) : ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v) := by
  have all (j : ℕ) : ∃ C, ∀ k (F : Finset (ι → ℕ)), ∑ α ∈ F, (1 + ∑ i, (α i : ℝ)) ^ j * ‖co (u k) α‖ ^ 2 ≤ C := by
    choose B' b' using fun i => v122109 hn (w807418 i) (j + 1) u (h i)
    refine ⟨Fintype.card (Option ι) ^ j * (B ^ 2 + ∑ i, B' i), fun k F => le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (v665726 hn (b k) F) (sum_le_sum fun i _ => b' i k F)) (by positivity))⟩
    rw [sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun α _ => ?_
    have q := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun o : Option ι => o.elim 1 fun i => (1 + α i : ℝ)) (fun o _ => by cases o <;> simp only [Option.elim] <;> positivity) j
    simp only [Fintype.sum_option, Option.elim, one_pow, card_univ] at q
    have s : (0 : ℝ) ≤ ∑ i, (α i : ℝ) := by positivity
    rw [← sum_mul, ← one_add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by linarith) j.le_succ).trans (le_trans ?_ q)) (sq_nonneg _)
    gcongr
    linarith
  have := FiniteDimensional.proper ℂ V
  obtain ⟨f, -, σ, w097175, t⟩ := (isCompact_univ_pi fun _ : ι → ℕ => isCompact_closedBall (0 : V) B).tendsto_subseq (x := fun k => co (u k)) fun k α _ =>
    mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' (by simpa using v665726 hn (b k) {α}) ((norm_nonneg _).trans (b k))).2
  replace t := tendsto_pi_nhds.1 t
  choose C hC using all
  have lim (j : ℕ) (F : Finset (ι → ℕ)) : ∑ α ∈ F, (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2 ≤ C j :=
    le_of_tendsto' (tendsto_finsetSum F fun α _ => ((t α).norm.pow 2).const_mul _) fun k => hC j (σ k) F
  obtain ⟨v, rfl⟩ := w510753 f fun j => summable_of_sum_le (fun α => by positivity) (lim j)
  refine ⟨v, σ, w097175, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have q := conv _ _ (fun α => (1 + ∑ i, (α i : ℝ)) ^ 1) (C := 2 * (C 1 + C 1)) (fun _ _ => sq_nonneg _) (fun k => hn (u (σ k) - v))
    (fun α => by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (t α)).pow 2) (fun k F => ?_) fun m => ⟨Fintype.piFinset fun _ => range m, fun α n => ?_⟩
  · simpa using q.sqrt
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hC 1 (σ k) F) (lim 1 F)) zero_le_two)
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun α _ => ?_
    rw [← mul_add, mul_left_comm, map_sub, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le)) (by positivity)
  · obtain ⟨i, l⟩ : ∃ i, m ≤ α i := by simpa using n
    have := single_le_sum (f := fun i => (α i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    have := (Nat.cast_le (α := ℝ)).2 l
    linarith
end w255218
theorem w151906 : w511487 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s o u ⟨_, b⟩ h =>
  w255218.v044035 (fun u => by simpa only [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.coe_algebraMap, Complex.ofReal_re] using Complex.hasSum_re (s.inner u u)) o.down (fun f => (s.range f).2) u b h
end w341306.w776185
