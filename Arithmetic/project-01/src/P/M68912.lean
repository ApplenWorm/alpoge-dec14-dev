import P.M52821
import P.M66688

namespace E291425
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure v347552 (f : v838904 w687479 N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → w687479
  step : ∀ n, x (n + 1) = f.v987712 (x n)
  w142858 : ∀ m n, m ≠ n → ∀ c : w687479, x m ≠ c • x n

namespace v347552
variable {f : v838904 w687479 N} (o : v347552 f)

theorem w843118 (m n : ℕ) : o.x (m + n) = (f.pow n).v987712 (o.x m) := by
  rw [v838904.w529610]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem w693740 : ∃ K : Subfield w687479, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := w214666 (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem w127987 (K : Subfield w687479) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => v105279 K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => v105279 K (o.x n i) := by
  choose F e1 e2 using fun i => v768555 K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := w338935 (k := w687479) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.w721993 y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => v105279 K (o.x n i)) = o.x n := fun n => funext fun i => w792752 (hx n i)
  refine w641568 (fun n i => v105279 K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.w142858 m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => v105279 K (o.x (n + 1) i)) = fun i => eval (fun j => v105279 K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (w792752 (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem w868101 (p : Fin (N + 1) → w687479) : ∀ᶠ n in atTop, ∀ c : w687479, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : w687479), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.w142858 m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.w142858 n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end v347552
end E291425
