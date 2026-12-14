import P.M01594

noncomputable section
namespace w439130.w078010
open w357961.w560388.w846893
open Finset

private lemma v551194 {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma w679794 {p m N : ℕ} (I : v174850 fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    w731930 p I (i, k) = 0 := by
  unfold w731930
  rw [v551194]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have w573381 : I v = 0 := by
      by_contra w713276
      have := hsupp v (Finsupp.mem_support_iff.2 w713276)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [w573381]
  · simp

private lemma w269732 {p m N : ℕ} (I : v174850 fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    w731930 p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : v973332 (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold w731930
  rw [v551194, v551194, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma w341370 (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma w844234 {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (w908846 : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (w446516 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with w677583
  set w573637 := univ.filter fun r : Fin N => i < r with w424545
  set w856118 := S.filter fun r => r < i with w593623
  have hiS : i ∈ S := by simp [S, hi]
  have w324358 : i ∉ w573637 := by simp [w573637]
  have w553790 : S.erase i = w856118 ∪ w573637 := by
    ext r
    simp only [S, w856118, w573637, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨w713276, hr⟩
      rcases lt_or_gt_of_ne w713276 with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint w856118 w573637 := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [w856118, w573637, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have w573601 : ∑ k, t i k = t i i + ∑ k ∈ w573637, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [w573637, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [w573637, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have w487403 : ∀ r ∈ w573637, ∑ k, t r k = ∑ k ∈ w573637, t r k := by
    intro r hr
    simp only [w573637, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [w573637, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ w573637, t i k + ∑ r ∈ w573637, ∑ k, t r k ≤ w573637.card * P := by
    rw [sum_congr rfl w487403]
    calc ∑ k ∈ w573637, t i k + ∑ r ∈ w573637, ∑ k ∈ w573637, t r k
        = ∑ r ∈ insert i w573637, ∑ k ∈ w573637, t r k := by rw [sum_insert w324358]
      _ ≤ ∑ r, ∑ k ∈ w573637, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ w573637, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ w573637, P := sum_le_sum fun k _ => hcol k
      _ = w573637.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ w856118, ∑ k, t r k ≤ w856118.card * P := by
    calc ∑ r ∈ w856118, ∑ k, t r k ≤ ∑ _r ∈ w856118, P := sum_le_sum fun r _ => w908846 r
      _ = w856118.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ w856118, ∑ k, t r k + ∑ r ∈ w573637, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, w553790, sum_union hdisj]
  have hcard : w856118.card + w573637.card + 1 ≤ N - j := by
    have h1 := w341370 N j
    have h2 := card_erase_add_one hiS
    rw [w553790, card_union_of_disjoint hdisj] at h2
    rw [← w677583] at h1
    omega
  have hmul : (w856118.card + w573637.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, w573601] at w446516
  nlinarith

theorem w267002 : w239307 := by
  intro p _ m N j T y I hsupp hW w908846 hcol w446516 i hi
  have key : T * p ^ m ≤ w731930 p I (i, i) + y * p ^ m :=
    w844234 (fun r k => w731930 p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => w679794 I hsupp h) w908846 hcol (by rw [← mul_assoc]; exact w446516) i hi
  have hd := w269732 (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end w439130.w078010
