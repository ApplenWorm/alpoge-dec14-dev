import P.M63090

noncomputable section
open scoped InnerProductSpace
namespace w341306.w776185.w590838
open Finset
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem w424715 {g : ℕ → ℝ} (w586492 : ∀ n, 0 ≤ g n) (h : Summable g) : Summable fun α : κ → ℕ => ∏ i, g (α i) := by
  refine summable_of_sum_le (c := ∏ _i : κ, ∑' n, g n) (fun α => prod_nonneg fun i _ => w586492 _) fun s => ?_
  refine (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i)) (fun α hα => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hα)
    fun α _ _ => prod_nonneg fun i _ => w586492 _).trans ?_
  rw [← prod_univ_sum (fun i => s.image (· i)) fun _ n => g n]
  gcongr with i
  exacts [fun i _ => sum_nonneg fun n _ => w586492 n, h.sum_le_tsum _ fun n _ => w586492 n]

theorem v930599 {f : (κ ⊕ κ → ℕ) → V} (h : ∀ j : ℕ, Summable fun α : κ ⊕ κ → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2) (v : V) :
    Summable fun α : κ → ℕ => ⟪v, f (Sum.elim α α)⟫_ℂ := by
  have h1 := (h (2 * Fintype.card κ)).comp_injective (i := fun α : κ → ℕ => Sum.elim α α) fun α β e => congrArg (· ∘ Sum.inl) e
  have h2 := w424715 (κ := κ) (fun n => by positivity) ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two))
  refine .of_norm_bounded ((h1.add h2).mul_left ‖v‖) fun α => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
  have l : ∏ i, ((α i + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + ∑ i, ((Sum.elim α α i : ℕ) : ℝ)) ^ (2 * Fintype.card κ) := by
    rw [pow_mul, ← card_univ, ← prod_const]
    gcongr with i
    rw [Nat.cast_add, Nat.cast_one, add_comm]
    gcongr
    exact single_le_sum (f := fun i => ((Sum.elim α α i : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ (.inl i))
  have p : (0 : ℝ) < ∏ i, ((α i + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [Function.comp_apply, prod_inv_distrib]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right l (sq_nonneg _)) le_rfl)
  generalize ∏ i, ((α i + 1 : ℕ) : ℝ) ^ 2 = w at p
  generalize ‖f _‖ = x
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_add, mul_inv_cancel₀ p.ne']
  nlinarith [sq_nonneg (w * x - 1 / 2)]

omit [Fintype κ] in
theorem shift (f : (κ ⊕ κ → ℕ) → V) (v : V) (i : κ) : ∑' α : κ → ℕ, ⟪v, ((√((α i : ℝ) + 1) : ℝ) : ℂ) • f (Sum.elim α α + Pi.single (.inr i) 1)⟫_ℂ =
    ∑' α : κ → ℕ, ⟪v, ((√(α i : ℝ) : ℝ) : ℂ) • f (Sum.elim α α - Pi.single (.inl i) 1)⟫_ℂ := by
  refine Eq.trans (tsum_congr fun α => ?_) ((add_left_injective (Pi.single i 1 : κ → ℕ)).tsum_eq fun α h => ⟨α - Pi.single i 1, tsub_add_cancel_of_le fun j => ?_⟩)
  · congr 3
    · simp
    · funext j
      cases j <;> simp [Pi.single_apply]
  · rcases eq_or_ne j i with rfl | n
    · rw [Pi.single_eq_same]
      exact Nat.one_le_iff_ne_zero.2 fun z => h (by simp [z])
    · simp [n]

end w341306.w776185.w590838

theorem w341306.w776185.v211985 : w341306.w776185.v810778 := by
  intro κ V S _ _ _ _ _ _ co c c' π v hs ho
  have w942729 := fun u => w590838.v930599 ((hs.range (co u)).1 ⟨u, rfl⟩) v
  refine ⟨⟨⟨fun u => ∑' α : κ → ℕ, ⟪v, co u (Sum.elim α α)⟫_ℂ, fun a b => ?_⟩, fun t a => ?_⟩, fun u => (w942729 u).hasSum, fun i u => ?_⟩
  · rw [← (w942729 a).tsum_add (w942729 b)]
    exact tsum_congr fun α => by rw [map_add, Pi.add_apply, inner_add_right]
  · refine Eq.trans (tsum_congr fun α => ?_) (tsum_mul_left (a := t))
    rw [map_smul, Pi.smul_apply, inner_smul_right]
  · exact (tsum_congr fun α => congrArg (⟪v, ·⟫_ℂ) (ho.down _ u _)).trans ((w590838.shift (co u) v i).trans (tsum_congr fun α => congrArg (⟪v, ·⟫_ℂ) (ho.up (.inl i) u (Sum.elim α α)).symm))
