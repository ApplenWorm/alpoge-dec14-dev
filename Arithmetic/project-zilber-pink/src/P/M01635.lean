module
public import P.M42020
public import P.M82388
public import P.M28274
public import P.M98193
public import P.M70893
public import P.M01722
public import P.M28661

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w003011
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

namespace w777531

theorem w753080 (z : w.W.M.F) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    (l.map fun i => w530770 z (u i)).sum ≤ w530770 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    linarith [w828581 z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]

theorem w696948 (z : w.W.M.F) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    ∑ i ∈ s, w530770 z (u i) ≤ w530770 z (w381257 s u) := by
  have h := w753080 w z u s.toList
  rw [Finset.sum_map_toList] at h
  exact h

theorem w690346 {n n' : w.W.M.F} (w339905 : w560912.w880964 n n') {σ : Type} (u : σ → w.W.M.F) (l : List σ)
    (hu : ∀ i ∈ l, w560912.w746031 n n' (u i)) :
    w530770 n ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => w530770 n (u i)).sum ∧
      w560912.w746031 n n' ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact ⟨by simp, (w339905.w584887 0).2 (by simp)⟩
  | cons a l ih =>
    have ih' := ih fun i hi => hu i (List.mem_cons_of_mem a hi)
    have ha := hu a List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨by rw [w339905.w772878 ha ih'.2, ih'.1], w339905.w867545 ha ih'.2⟩

theorem w862793 {n n' : w.W.M.F} (w339905 : w560912.w880964 n n') {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, w560912.w746031 n n' (u i)) : w530770 n (w381257 s u) = ∑ i ∈ s, w530770 n (u i) := by
  have h := (w690346 w w339905 u s.toList fun i hi => hu i (Finset.mem_toList.1 hi)).1
  rw [Finset.sum_map_toList] at h
  exact h

theorem w674053 (n : ℕ) : w604244 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [w604244]

theorem v582706 (sc : w816080) (g : ℝ) (hg : 1 ≤ g) :
    g * (100 * sc.e * sc.T) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 ∧
      g * (100 * sc.e * sc.T ^ 2) ≤ 1000 * g ^ 2 * sc.e * sc.T ^ 2 := by
  have he := sc.w126749
  have hT := sc.w487912
  have h0 : 0 ≤ g * sc.e * sc.T := by positivity
  have h1 : (1 : ℝ) ≤ 10 * g * sc.T := by nlinarith
  have h2 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · nlinarith [mul_le_mul_of_nonneg_left hg h2]

end w777531

open Classical in
theorem w873738 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) :
    |w530770 (w.w897876 w381627 J γ X) (w851296 w.W X) - w178017.w085601 sc a γ| ≤ o := by
  obtain ⟨B, hB, -⟩ := w369767.w503276 hX (v724198.w873154 hX.1)
  have hB' : Setoid.ker X = B.v910903 := hB
  have w707145 : w851296 w.W X = B.top w.W := by
    unfold w851296 w036615.top; rw [hB']
  have w339905 := w993584.w979953 w.tov166225 B
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ w381627 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have w159769 : w.w897876 w381627 J γ X = w381257 Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hk : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w560912.w746031 (B.top w.W) (B.v480196 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ w381627
    · rw [hy]; simp only [dif_pos h]
      exact w993584.w392941 w.tov166225 B (v050344.on ((J ⟨(γ, τ'), h⟩).fix X hX) (show B.w901580 X from hB'.ge))
    · rw [hy]; simp only [dif_neg h]
      exact (w339905.w584887 0).2 (by simp)
  have w220495 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      |w530770 (B.top w.W) (y τ') - w604244 sc.n (a (γ, τ'))| ≤ 100 * sc.e * sc.T := by
    intro τ' _
    by_cases h : (γ, τ') ∈ w381627
    · rw [hy]; simp only [dif_pos h]
      rw [w044525, ← w707145]
      exact w178017.w514595.w535850 w (J ⟨(γ, τ'), h⟩) hc hX
    · rw [hy]; simp only [dif_neg h, w087532, ha0 _ h, w777531.w674053, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) sc.w126749.le) (by linarith [sc.w487912])
  rw [w159769, w707145, w044525, w777531.w862793 w w339905 _ _ hk, w178017.w085601, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum w220495).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (w777531.v582706 sc _ hg).1.trans ho

open Classical in
theorem w617281 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) (B : w036615) (hB : w225675 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -w178017.w085601 sc a γ - o ≤ w530770 (w.w897876 w381627 J γ X) (B.v480196 w.W) := by
  obtain ⟨y, hy⟩ : ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F,
      y = fun τ' => if h : (γ, τ') ∈ w381627 then (J ⟨(γ, τ'), h⟩).Y X else 0 := ⟨_, rfl⟩
  have w159769 : w.w897876 w381627 J γ X = w381257 Finset.univ y := by rw [hy]; rfl
  have hg : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have w220495 : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      -w604244 sc.n (a (γ, τ')) - 100 * sc.e * sc.T ^ 2 ≤ w530770 (B.v480196 w.W) (y τ') := by
    intro τ' _
    by_cases h : (γ, τ') ∈ w381627
    · rw [hy]; simp only [dif_pos h]
      rw [w044525]
      exact w178017.w514595.w390090 w (J ⟨(γ, τ'), h⟩) hc hX B hB
    · rw [hy]; simp only [dif_neg h, w087532, ha0 _ h, w777531.w674053]
      have := sc.w126749
      nlinarith [sq_nonneg sc.T]
  have hs := (Finset.sum_le_sum w220495).trans (w777531.w696948 w (B.v480196 w.W) Finset.univ y)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hb := (w777531.v582706 sc _ hg).2
  rw [w159769, w044525]
  unfold w178017.w085601
  linarith

end w883580.Field.v690086.w003011
