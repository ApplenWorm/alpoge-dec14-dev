import P.M84741
import P.M89270
import P.M73162
import P.M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up)
open w581521.w926680.T (v185148 clear)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {T : ℝ}
theorem w039468 (w293067 : w399838.w930260.w883958) (g : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 g) (w399838.w930260.v836415 3) w399838.w930260.w943200 fun (C : ℕ) => 0 < C ∧ ∀ σ ∈ w499241 g, ∀ (𝒜 : Set (v460876 g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, w238469 (w163463 A) ∧ v558972 (w040329 σ) (w163463 A) ≤ ν) → w040329 σ ∈ Submodule.span ℝ (w163463 '' 𝒜) → ∃ δ : w810138.w467740 g,
      (∀ i j, |w040329 (w810138.v089970 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, w238469 A → ∀ i j, (w163463 δ.1 * A * w163463 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * v558972 (w040329 σ) A := by
  obtain ⟨c, hc, w293067⟩ := w293067 g
  obtain ⟨a, ha, H⟩ := w399838.w930260.w844347.w886459 w810138.w314442 g hc
  obtain ⟨b, hb, H'⟩ := w399838.w930260.w844347.v873229 w810138.w449285 g ha
  have m0 := lt_min ha hb
  obtain ⟨R, hR⟩ := w399838.w930260.w394225 (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
  obtain ⟨w588463, w678882, w355143, w886707⟩ : 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν w450665 h hs => ?_⟩
  obtain ⟨δ, r⟩ := w293067 σ hσ
  have e := w810138.w645496.T.w982188 w465531 δ hσ
  obtain ⟨χ, x1, w838305⟩ : ∃ χ : w613553 g → ℝ, (∀ i, χ (.inl i) = ((w810138.v089970 δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (w810138.v089970 δ.1 σ i i).im) ∧
    w810138.w654877 a (w810138.w814766 (w810138.v089970 δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((w810138.w650836 _ _ _ _ _ m0 ((w810138.w650836 _ Unit _ _ _ ha w838305).1 _ m0 (min_le_left _ _))).2 _ _
    ((w810138.w650836 _ Unit _ _ _ hb (H' _ _ w838305).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, w238469 A → ∀ i j, χ i * (χ j)⁻¹ * (w163463 δ.1 * A * w163463 δ⁻¹.1) i j ^ 2 ≤ R * v558972 (w040329 σ) A := fun A s i j => by
    have n : v558972 (w040329 σ) A = v558972 (w040329 (w810138.v089970 δ.1 σ)) (w163463 δ.1 * A * w163463 δ⁻¹.1) := by
      rw [v558972, v558972, e, ← mul_assoc, trace_mul_comm _ (w163463 δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (w163463 δ⁻¹.1) (w163463 δ.1), w009280, one_mul]
    have s' := w810138.w645496.T.w745746 δ s
    generalize w163463 δ.1 * A * w163463 δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = v558972 (w040329 σ) A by
      rw [n, v558972, ← w810138.w645496.T.v179057 w550940 r.1 s', ← w810138.w645496.T.w018545, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) w886707).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have w483137 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le w588463 w450665
  have w223984 : ∀ i, (w810138.v089970 δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (w163463 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (w163463 δ.1 * w163463 A * w163463 δ⁻¹.1) _ _ = 0
    rw [← w798397, ← w798397, w163463, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have w617143 : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left w617143 (mul_self_nonneg (w810138.v089970 δ.1 σ i i).im)]
  have y2 : ∀ i, ((w810138.v089970 δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 w678882).trans (le_mul_of_one_le_right R.cast_nonneg w450665))
  have w501625 : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, w223984 i⟩, by rw [(x1 i).2]; exact ⟨w223984 i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |w810138.v509967 ((w810138.v089970 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) w678882).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (w223984 i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have w570428 := (le_mul_of_one_le_left (abs_nonneg _) w355143).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((w040329 (w810138.v089970 δ.1 σ) + w810138.v509967 ((w810138.v089970 δ.1 σ).map im)) i j) (w810138.v509967 ((w810138.v089970 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left w483137 R.cast_nonneg, mul_le_mul_of_nonneg_right w588463 (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := w838305.2.1 i
    have p2 := w838305.2.1 j
    have w456038 := k A s i j
    have := mul_le_mul (mul_le_mul (w501625 i).2 (w501625 j).1 p2.le (by positivity)) w456038 (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((w163463 δ.1 * A * w163463 δ⁻¹.1) i j)]
variable (h : w775528 D l r τ B q) {m : ℕ} {V : w427199 D.n ℤ} {R : Fin D.n → v460876 g ℤ}
include h
omit h
theorem w295977 (w293067 : w399838.w930260.w883958) (w398810 : w349292) : w938699 (w185926 := (w399838.w930260.v836415 9)) (Sₜ := w399838.w930260.w632472.top) fun c q D _ l r τ B => ∃ m V R, w873665 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ w409063 D (w093127 l), w739545 D Z y → ∃ P δ, w457959 D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, w456816⟩ := w039468 w293067 g
  obtain ⟨c, w398810⟩ := w398810 n
  obtain ⟨e, e1, e2, w694113⟩ := w399838.w930260.w224045 <| show ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e from ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 w456038 h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := w084346 h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w752523 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k w450000 => le_self_pow₀ (by linarith) w450000.ne'
  have w066881 : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ w858269 (by linarith) _).trans (w487574 t (by omega)))
  have w087246 : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((w860834 t _).trans (w487574 t (Nat.le_succ _))))).trans ((v638756 t _).trans (w487574 t w694113))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := w487574 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (w860834 t _).trans (w487574 t (by omega)), w066881.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    w087246.trans l1⟩, fun y hy w512847 => ?_⟩
  obtain ⟨P, hP⟩ := (w398810 D B n1 s1 w456038 3 Z y w512847).1
  replace hP : ∀ i, w770535 D y (w283547 (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ w487574 (hx ▸ t) e2)
  obtain ⟨Z', w617143, w020316⟩ := w481399 h
  have w468464 : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := w456816 _ (v458770 h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.v062926 h hy (P.1ᵀ i)
        refine ⟨(z.v558972 h hy f1).1, (z.v558972 h hy f1).2.trans ?_⟩
        have := w477217 hy.1 (w283547 (P.1ᵀ i))
        have := w477217 hy.1 (w283547 (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(w617143 A a).2.1, (w415748 (v458770 h hy) (w617143 A a).2.1 ((w020316 y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (w617143 A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((w020316 y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := w535793 P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = w163463 V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, w454314 _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((v185148 _ _ t).trans (w487574 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (v185148 _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))
end w581521.w926680.R
