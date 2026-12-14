module
public import P.M34956
public import P.M85458
public import P.M03355
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253


@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w357961.w560388 w903466 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace w743368

theorem w885737 {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → w131897 → ZMod m} {ω ω' : w131897}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    w026286 X i j c α ω = w026286 Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [w026286, h]
  · simp [w026286, Function.update_of_ne hα, h]

theorem w246845 {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → w131897 → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : w131897) : w026286 (w026286 X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [w026286, Function.update_of_ne hij.symm]
  · simp [w026286, Function.update_of_ne hα]

theorem w521121 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, v780494 (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (w063112.w030168 fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (v724198.w268309 (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem w685996 (hij : i ≠ j) (E : I → w131897 → ZMod (p ^ n)) (s : Option ℤ) :
    w026286 E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = w798301 E i j s := by
  rcases s with _ | s
  · funext ω; simp [w026286, w798301, Function.update_of_ne hij.symm]
  · funext ω; simp [w026286, w798301]

theorem w585915 (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem w365504 (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem w778673 (hij : i ≠ j) (G : I → w131897 → ZMod (p ^ n)) (s : Option ℤ) :
    w999350 (w026286 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (w026286 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (w702647 p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [v957874, Fin.sum_univ_two, w026286, Function.update_of_ne hij.symm]
    · funext ω; simp [v957874, Fin.sum_univ_two, w026286]
    · simp [w339665, w702647, w026286, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [v957874, Fin.sum_univ_two, w026286, Function.update_of_ne hij.symm]
    · funext ω; simp [v957874, Fin.sum_univ_two, w026286, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (w117678 p 0) (Subsingleton.elim _ _)
      · rw [w790421, w790421, Units.val_one, one_mul]
        simp [w339665, w702647, w026286, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem w972683 (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (w354103 : 0 ≤ w139207)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) (w005286 : w369767 fun ω α => E'' α ω)
    (w800729 : ∀ (s : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E i j s α ω ≠ w026286 E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : w225675 u ≤ 2 * w139207 * T) :
    w225675 (Cone.w784561 N' (Function.update (w072395 (w839212 S n b E i j)) w u)) ^ 2 ≤
      w225675 (Cone.w784561 N' (Function.update (w072395 (w839212 S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * w139207 ^ 2 * T ^ 2 * w176568 (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := w176568 ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have w018247 : 0 ≤ φ := Real.sqrt_nonneg _
  have w404670 : 0 ≤ T := by linarith
  have w041845 : ∀ α, ∀ μ ∈ w357961.w560388.v383305 p, b α 0 μ ≤ w139207.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ w354103]; exact w536209 α 0 μ
  have w472331 : √(Fintype.card I : ℝ) * w176568 ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left w404670]; nlinarith
    have h2 : w176568 ε (n * Real.log p) ≤ φ := by
      simp only [hφ, w176568]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) w404670
  have hdist : ∀ s : ℤ, dist (w839212 S n b E i j s) (w839212 S n b E'' i j s) ≤ 4 * w139207 * T * φ := by
    intro s
    have := w125577 S b hb w041845 hij hE w005286 hε0 (by linarith) w800729 s
    rw [Real.coe_toNNReal _ w354103] at this
    calc _ ≤ _ := this
      _ ≤ 4 * w139207 * (T * φ) := by gcongr
      _ = _ := by ring
  have w254702 : ∀ (E₀ : I → w131897 → ZMod (p ^ n)), (w369767 fun ω α => E₀ α ω) → ∀ s : ℤ,
      w225675 (w839212 S n b E₀ i j s) ≤ w139207 * T := by
    intro E₀ w636585 s
    have hu := w259887 hij w636585 (s : ZMod (p ^ n))
    have := Cone.w555798 S hb w041845 hu
    rw [Real.coe_toNNReal _ w354103] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ w354103)
    rw [Real.sqrt_le_left w404670]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) w404670
    nlinarith
  set z := Function.update (w072395 (w839212 S n b E i j)) w u with hz
  set w855427 := Function.update (w072395 (w839212 S n b E'' i j)) w u with w489167
  have w775185 : ∀ v, dist (z v) (w855427 v) ≤ 4 * w139207 * T * φ := by
    intro v
    by_cases w573381 : v = w
    · rw [w573381, hz, w489167, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, w489167, Function.update_of_ne w573381, Function.update_of_ne w573381]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have w815141 : ∀ v, w225675 (z v) + w225675 (w855427 v) ≤ 4 * w139207 * T := by
    intro v
    by_cases w573381 : v = w
    · rw [w573381, hz, w489167, Function.update_self, Function.update_self]; linarith
    rw [hz, w489167, Function.update_of_ne w573381, Function.update_of_ne w573381]
    cases v with
    | infty =>
      have h0 : w225675 (0 : W.M.F) = 0 := dist_self _
      show w225675 (0 : W.M.F) + w225675 (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg w354103 w404670]
    | coe v0 =>
      change w225675 (w839212 S n b E i j (v0.val : ℤ)) + w225675 (w839212 S n b E'' i j (v0.val : ℤ)) ≤ _
      have := w254702 E hE (v0.val : ℤ)
      have := w254702 E'' w005286 (v0.val : ℤ)
      have : 0 ≤ w139207 * T := mul_nonneg w354103 w404670
      linarith
  have key := w488301 N' z w855427 OnePoint.infty
  rw [w769942.w400087, w769942.w400087] at key
  have hs1 : ∑ v ∈ N', dist (z v) (w855427 v) ≤ N'.card * (4 * w139207 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => w775185 v
  have w344415 : ∑ v ∈ N', (w225675 (z v) + w225675 (w855427 v)) ≤ N'.card * (4 * w139207 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => w815141 v
  have w659897 : 0 ≤ ∑ v ∈ N', dist (z v) (w855427 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have w728137 := mul_le_mul hs1 w344415 (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [w728137, key]

end w743368

end w883580.Field
