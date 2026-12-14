module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w351061 Height

namespace w010542

lemma w567055 {t c : ℝ} {n : ℕ} (hn : 0 < n) (hc : 1 ≤ c)
    (h : 1 < t → t ^ n ≤ c * t ^ (n - 1)) : max t 1 ≤ c := by
  refine max_le ?_ hc
  by_contra hlt
  push Not at hlt
  have h1 : 1 < t := lt_of_le_of_lt hc hlt
  have hp : 0 < t ^ (n - 1) := pow_pos (by linarith) _
  have hs : t ^ n = t * t ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have := h h1
  rw [hs] at this
  have := le_of_mul_le_mul_right this hp
  linarith

variable {F : Type} [Field F]

lemma w388125 (v : AbsoluteValue F ℝ) {n : ℕ} (hn : 0 < n) (a : ℕ → F) (x : F)
    (hx : x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    max (v x) 1 ≤ n * ∏ i ∈ Finset.range n, max (v (a i)) 1 := by
  have hM : 1 ≤ ∏ i ∈ Finset.range n, max (v (a i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine w567055 hn (one_le_mul_of_one_le_of_one_le hn' hM) fun h1 ↦ ?_
  have he : x ^ n = -∑ i ∈ Finset.range n, a i * x ^ i := eq_neg_of_add_eq_zero_left hx
  calc v x ^ n = v (x ^ n) := (map_pow v x n).symm
    _ = v (∑ i ∈ Finset.range n, a i * x ^ i) := by rw [he, map_neg_eq_map]
    _ ≤ ∑ i ∈ Finset.range n, v (a i * x ^ i) := v.sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, (∏ j ∈ Finset.range n, max (v (a j)) 1) * v x ^ (n - 1) := by
        gcongr with i hi
        rw [map_mul, map_pow]
        gcongr
        · exact Finset.le_prod_max_one hi fun j ↦ v (a j)
        · exact h1.le
        · have := Finset.mem_range.1 hi; omega
    _ = n * (∏ i ∈ Finset.range n, max (v (a i)) 1) * v x ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

lemma w029022 {v : AbsoluteValue F ℝ} (w573381 : IsNonarchimedean v) {n : ℕ} (hn : 0 < n)
    (a : ℕ → F) (x : F) (hx : x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    max (v x) 1 ≤ ∏ i ∈ Finset.range n, max (v (a i)) 1 := by
  have hM : 1 ≤ ∏ i ∈ Finset.range n, max (v (a i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn.ne'
  refine w567055 hn hM fun h1 ↦ ?_
  have he : x ^ n = -∑ i ∈ Finset.range n, a i * x ^ i := eq_neg_of_add_eq_zero_left hx
  calc v x ^ n = v (x ^ n) := (map_pow v x n).symm
    _ = v (∑ i ∈ Finset.range n, a i * x ^ i) := by rw [he, map_neg_eq_map]
    _ ≤ (Finset.range n).sup' hs (fun i ↦ v (a i * x ^ i)) := w573381.apply_sum_le_sup hs
    _ ≤ (∏ j ∈ Finset.range n, max (v (a j)) 1) * v x ^ (n - 1) := by
        refine Finset.sup'_le hs _ fun i hi ↦ ?_
        rw [map_mul, map_pow]
        gcongr
        · exact Finset.le_prod_max_one hi fun j ↦ v (a j)
        · exact h1.le
        · have := Finset.mem_range.1 hi; omega

variable [AdmissibleAbsValues F]

open AdmissibleAbsValues Function in
@[fun_prop]
lemma w050081 (x : F) : (fun v : nonarchAbsVal ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  refine Set.Finite.subset (hasFiniteMulSupport hx) fun v w573381 ↦ ?_
  simp only [mem_mulSupport] at w573381 ⊢
  intro h
  exact w573381 (by rw [h, max_self])

open AdmissibleAbsValues in
lemma w867356 {n : ℕ} (hn : 0 < n) (a : ℕ → F) (x : F)
    (hx : x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    mulHeight₁ x ≤ (n : ℝ) ^ totalWeight F * ∏ i ∈ Finset.range n, mulHeight₁ (a i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦ w050081 (a i), ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ w388125 v hn a x hx
  · exact finprod_le_finprod₀ (w050081 x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ w050081 (a i)) _) fun v ↦
      w029022 (isNonarchimedean _ v.prop) hn a x hx

lemma w357921 {n : ℕ} (hn : 0 < n) (a : ℕ → F) (x : F)
    (hx : x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    logHeight₁ x ≤ totalWeight F * Real.log n + ∑ i ∈ Finset.range n, logHeight₁ (a i) := by
  simp only [logHeight₁_eq_log_mulHeight₁]
  have : ∀ i ∈ Finset.range n, mulHeight₁ (a i) ≠ 0 := fun _ _ ↦ by positivity
  have : (n : ℝ) ^ totalWeight F ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  pull (disch := first | assumption | positivity) Real.log
  exact Real.log_le_log (by positivity) (w867356 hn a x hx)

end w010542

open w010542 in
private lemma w560716 {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n) (a : ℕ → F) (x : F)
    (hx : x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    ht x ≤ Real.log n + ∑ i ∈ Finset.range n, ht (a i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := w357921 hn a x hx
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  simp_rw [div_mul_cancel₀ _ hd.ne']
  linarith

theorem w311577 : w010542 := by
  intro w129731 K _ _ τ _ y f hf
  classical
  have hint : IsIntegral (adjoin ℚ (Set.range y)) f := hf.isIntegral
  set p := minpoly (adjoin ℚ (Set.range y)) f with hp
  have w295639 : p.Monic := minpoly.monic hint
  have hn : 0 < p.natDegree := minpoly.natDegree_pos hint
  set n := p.natDegree
  let a : ℕ → K := fun i ↦ (p.coeff i : K)
  have hrel : f ^ n + ∑ i ∈ Finset.range n, a i * f ^ i = 0 := by
    have h0 := minpoly.aeval (adjoin ℚ (Set.range y)) f
    rw [← hp, w295639.as_sum] at h0
    simpa [a, Algebra.smul_def] using h0
  obtain ⟨G, C, hC, hG⟩ := w129731 K τ y ((Finset.range n).image a) fun g hg ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    exact (p.coeff i).2
  refine ⟨G ∪ (Finset.range n).image a ∪ {f}, Real.log n + n * C,
    add_nonneg (Real.log_natCast_nonneg n) (by positivity), fun F _ _ z hz ↦ ?_⟩
  have hmem : ∀ g ∈ G ∪ (Finset.range n).image a ∪ {f}, g ∈ z.A := hz.1
  have hfA : f ∈ z.A := hmem f (by simp)
  have w772803 : ∀ i ∈ Finset.range n, a i ∈ z.A := fun i hi ↦ hmem _ (by simp [Finset.mem_image_of_mem a hi])
  have w107972 : ∀ g (h : g ∈ z.A), z.val g = z.φ ⟨g, h⟩ := fun g h ↦ dite_eq_left_of_eq_true (eq_true h)
  have w432456 : z.val f ^ n + ∑ i ∈ Finset.range n, z.val (a i) * z.val f ^ i = 0 := by
    have key : (⟨f, hfA⟩ : z.A) ^ n + ∑ i ∈ (Finset.range n).attach,
        (⟨a i, w772803 i i.2⟩ : z.A) * (⟨f, hfA⟩ : z.A) ^ (i : ℕ) = 0 := by
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach (Finset.range n) fun i ↦ a i * f ^ i]
      exact hrel
    have := congrArg z.φ key
    simp only [map_add, map_pow, map_sum, map_mul, map_zero] at this
    rw [w107972 f hfA, ← Finset.sum_attach (Finset.range n) fun i ↦ z.val (a i) * z.φ ⟨f, hfA⟩ ^ i]
    simpa [w107972 _ (w772803 _ _)] using this
  have hS : 0 ≤ ∑ i, ht (z.val (y i)) :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w639332 : ∀ i ∈ Finset.range n, ht (z.val (a i)) ≤ C * (1 + ∑ i, ht (z.val (y i))) := fun i hi ↦
    hG F z (fun g hg ↦ hmem g (by simp [hg])) _ (Finset.mem_image_of_mem a hi)
  calc ht (z.val f) ≤ Real.log n + ∑ i ∈ Finset.range n, ht (z.val (a i)) := w560716 hn _ _ w432456
    _ ≤ Real.log n + ∑ _i ∈ Finset.range n, C * (1 + ∑ i, ht (z.val (y i))) := by gcongr with i hi; exact w639332 i hi
    _ ≤ (Real.log n + n * C) * (1 + ∑ i, ht (z.val (y i))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have := Real.log_natCast_nonneg n
      nlinarith

end w387988.w897473
