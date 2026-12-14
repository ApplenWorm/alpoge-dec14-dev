import P.M54720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.w205455
open Matrix Complex w581521
open w810138 (w613553 v460876 w300491 w238469 w499241 w040329 v804937 w805591 w073643)
open w810138.w468798 (w074208 sym)
open w228282 (v602622 w601501 w819929 w907858 w781981 v708981 v918804 w340883 w833695 w982834 w772616 w599178 w694113)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def w497977 (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def w682678 (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ w497977 z
theorem w942729 [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem w682678.le (h : w682678 z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ w497977 z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem w962180 (h : f ∈ w497977 z) : w682678 z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem w682678.add (h : w682678 z X) (h' : w682678 z Y) : w682678 z fun t => X t + Y t := by simp only [w682678, ofReal_add]; exact add_mem h h'
theorem v958648 (x : ℝ) : w682678 z fun _ => x := (w497977 z).algebraMap_mem _
theorem w682678.v078602 [Fintype a] {X : a → ι → ℝ} (h : ∀ k, w682678 z (X k)) : w682678 z fun t => ∑ k, X k t := by simpa only [w682678, ofReal_sum] using w942729 h
theorem w682678.w857491 (h : w682678 z X) (C : ℝ) (N : ℕ) : w682678 z fun t => C * X t ^ N := by
  simp only [w682678, ofReal_mul, ofReal_pow]; exact mul_mem (v958648 C) (pow_mem h N)
theorem w733006 [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ w497977 z) : w682678 z fun t => ‖p t‖ := (w682678.v078602 fun k => w962180 (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def w892880 (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem w892880.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : w892880 R F) (h' : w892880 R F') : w892880 R fun t => F t * F' t :=
  fun i j => w942729 fun k => mul_mem (h i k) (h' k j)
theorem w892880.w344810 (h : w892880 (w497977 z) F) (i j) : w682678 z (fun t => (F t).map re i j) ∧ w682678 z fun t => (F t).map im i j :=
  ⟨(w962180 (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (w962180 (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem w701199 [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem w565009 {Y : w427199 g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem w516934 {Y : w427199 g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : w295602 g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem v081207 {G : ℕ} {τ : w300491 G} (h : τ.IsSymm) : sym (w074208 τ) = τ := by
  ext i j
  simp only [sym, w074208, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem w584010 {τ : ι → w300491 g} (m : ∀ t, τ t ∈ w499241 g) (h : ∀ i j, w682678 z fun t => w040329 (τ t) i j) : w892880 (w497977 z) τ := by
  have y : w892880 (w497977 z) fun t => v708981 ((τ t).map im) := fun i j =>
    ((w962180 (h (.inl i) (.inr i))).add (w962180 (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(w040329 (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((w565009 (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := w892880.mul (F := fun t => v708981 ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((w497977 z).smul_mem (y i j) I) using 2 with t
  change _ = (v708981 _ * v708981 _ : w300491 g) i j + _
  rw [← w517237, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [v708981, mul_comm I]
theorem w609506 (M : w819929) (w654583 : w907858) (w882884 : w781981) {T : ι → w300491 (g + r)} (m : ∀ t, T t ∈ w982834 g r) (h : w892880 (w497977 z) fun t => w228282.w779923 (T t))
    {S : w599178 r ℝ} (s : ∀ t, (w833695 (T t)).map im = S) {F} (hF : w228282.w468798.w245315 F) : (fun t => F (w074208 (T t))) ∈ w497977 z := by
  have k := h.w344810
  simp only [fun t => (w129663 M w882884 (m t)).1, fun t => (w129663 M w882884 (m t)).2] at k
  have c : ∀ i j, w682678 z fun t => w040329 (v918804 (T t)) i j := fun i j => by simpa only [w151301] using (k (w694113 g r (.inl i)) (w694113 g r (.inl j))).1
  have v : w892880 (w497977 z) fun t => v708981 (w340883 (T t)) := fun i j => show w682678 z fun t => w340883 (T t) i j by
    simpa only [w974510] using (k (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j)))).2
  have τ := w584010 (fun t => (m t).2) c
  have σ : w892880 (w497977 z) fun t => w833695 (T t) := fun i j => by
    convert add_mem ((w497977 z).smul_mem (k (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j)))).2 2⁻¹) ((w497977 z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [v602622, w228282.w683382, ← s t]
  have w := w892880.mul (F := fun t => w805591 (v918804 (T t))) (by
    rintro i (j | j)
    exacts [(w497977 z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := w892880.mul (F := fun t => (v708981 (w340883 (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := w892880.mul (F := fun t => (w805591 (v918804 (T t)) * v708981 (w340883 (T t)))ᵀ) (F' := fun t => v708981 (w340883 (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : w892880 (w497977 z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((w654583 g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [w228282.v749107, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((w497977 z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((v958648 (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.v078602 fun i => .v078602 fun j => w962180 (a i j))).add
    (.v078602 fun i => .v078602 fun j => w962180 (c (.inr i) (.inl j)))).w857491 C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have w042049 : 0 ≤ ∑ i, ∑ j, ‖(w040329 (v918804 (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := w701199 fun i j => norm_nonneg (T t i j)
  refine hF _ ((v081207 (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [w228282.w468798.w864329, w810138.w468798.w117227, v081207 (m t).1, v081207 (τ := v918804 (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), w516934 (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (w833695 (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [w701199 (fun i j => (Real.exp_pos |S i j|).le) i j]
end w175273.w205455
