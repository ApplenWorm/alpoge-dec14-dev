module
public import P.M28860
public import P.M19130

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open Finset NumberField Height Module w439130.V.w618655 w439130.V.w618655.w798481 w439130.V.v878938 w313156 System
  w339702 w458312

private theorem w059932 (S : System) (lead : S.B → S.σ) (hl : S.w892719 lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.v724991 x v) (hN : S.w192684 lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0) ∧ (∀ w, S.w105166 lead x v (b w) ≠ 0) ∧
      logHeight (S.w349835 v) ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w485692 S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => w484971 S h hl hN w
  choose b hb hbu w917417 using fun w : FinitePlace F => w614010 S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, w857782⟩ := w267053 x
  obtain ⟨w074002, w944431⟩ := w267053 (S.w349835 v)
  obtain ⟨w561525, w828013⟩ := w267053 (fun k : S.Frame => S.w105166 lead x v k)
  set T := T1 ∪ w074002 ∪ w561525 with hT
  have w902941 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have w870312 : ∀ w ∉ T, w ∉ w074002 := fun w hw h2 => hw (by simp [hT, h2])
  have w599381 : ∀ w ∉ T, w ∉ w561525 := fun w hw h3 => hw (by simp [hT, h3])
  have w759487 : S.w349835 v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.w349835 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.w349835 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set w990159 : InfinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (a w))) with w353089
  set w003597 : FinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (b w))) with w607588
  have hH : logHeight (S.w349835 v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    w142139 (S.w349835 v) ⟨Sum.inl, rfl⟩ w759487 T fun w hw i hi => w944431 w (w870312 w hw) i hi
  have hB : ∀ s, w485692 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    w142139 (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => w857782 w (w902941 w hw) l hl'
  have hF : w449595 (S.w105166 lead x v) (S.w794167 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w + ∑ w ∈ T, w003597 w := by
    rw [w449595]
    congr 1
    refine (finsum_congr (g := w003597) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.w794167 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, w607588]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra w738511
    apply hw
    dsimp only
    rw [w828013 w (w599381 w w738511) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ w990159 w + ∑ s, M s w + c0 := by
    intro w
    have w281186 : 0 < w (S.w105166 lead x v (a w)) := w.1.pos (ha w).1
    have w869803 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have w106157 : 0 < ⨆ J, w (S.w349835 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [w759487, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have w728137 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => w869803 s
    have hle : (⨆ J, w (S.w349835 v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have w463900 := Real.log_le_log w106157 hle
    rw [Real.log_mul hK.ne' (mul_pos w728137 w281186).ne', Real.log_mul w728137.ne' w281186.ne',
      Real.log_prod (fun s _ => (w869803 s).ne'), ← mul_pow, Real.log_pow] at w463900
    simp only [hP, w353089, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ w003597 w + ∑ s, M' s w := by
    intro w
    have w281186 : 0 < w (S.w105166 lead x v (b w)) := w.1.pos (hb w).1
    have w869803 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have w106157 : 0 < ⨆ J, w (S.w349835 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [w759487, map_one]))
    have w728137 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => w869803 s
    have hle : (⨆ J, w (S.w349835 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (b w)) :=
      Real.iSup_le (w917417 w) (by positivity)
    have w463900 := Real.log_le_log w106157 hle
    rw [Real.log_mul w728137.ne' w281186.ne', Real.log_prod (fun s _ => (w869803 s).ne')] at w463900
    simp only [hP', w607588, hM']
    linarith
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * w990159 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          w098827, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, w003597 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (w003597 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have w694113 : ∑ s, w485692 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, w694113]
  linarith

private theorem w889264 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have w759487 : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have w004267 : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le w759487 8 (G m)).trans (w004267 ▸ hS.2 m)
  have w462571 : n * ((n + 1) * 3) ≤ w522146 a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have w911673 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans w911673))
  have w463900 : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (w462571.trans (hS.1.2 m)).trans hG

theorem w710878 : w426908 w044721 := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := w059932 S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact w889264 hS S.σ S.ν

end w439130.V.v817492
