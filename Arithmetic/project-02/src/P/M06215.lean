import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w131507.v578396 (τ : ℝ) (i : ℕ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (2 * τ - τ ^ 2) * (i * (i - 1) / 2) ≤ ∑ N ∈ Finset.Icc 1 ⌈τ * i⌉₊, (i - N : ℝ) := by
  have sum : ∀ m : ℕ, ∑ N ∈ Finset.Icc 1 m, (i - N : ℝ) = i * m - m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  rw [sum]
  have hi : (0 : ℝ) ≤ i := by positivity
  have h2 : τ * i ≤ ⌈τ * i⌉₊ := Nat.le_ceil _
  have h3 : (⌈τ * i⌉₊ : ℝ) ≤ i := by exact_mod_cast Nat.ceil_le.2 (by nlinarith)
  generalize (⌈τ * i⌉₊ : ℝ) = m at h2 h3
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · have : m = 0 := le_antisymm (by simpa using h3) (by simpa using h2)
    simp [this]
  have h4 : (1 : ℝ) ≤ i := by exact_mod_cast hp
  have hm : 0 ≤ m := (mul_nonneg h0 hi).trans h2
  have g1 : (2 * τ - τ ^ 2) * i ^ 2 ≤ 2 * i * m - m ^ 2 := by
    have : 0 ≤ (m - τ * i) * (2 * i - m - τ * i) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have g2 := mul_le_mul_of_nonneg_right g1 (by linarith : (0 : ℝ) ≤ i - 1)
  have w731638 : 0 ≤ m * (i - m) := mul_nonneg hm (by linarith)
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < i)
  nlinarith

theorem w203886 : w443028 := by
  intro hm hG hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB a a' i r e c τ ha ha' hl hτ hd
  obtain ⟨φ, hφ, w713276⟩ := hP L Ω F t ht hg X b S M hM hB (a + a' + i) (fun β => ⌈τ β * i⌉₊) r e
    (by omega) hl.span hl.on fun v w573381 => by
      have hi : (0 : ℝ) ≤ i := by positivity
      have h1 : ∑ β ∈ S.w076362 with β.1 = v, (⌈τ β * i⌉₊ : ℝ) ≤ ∑ β ∈ S.w076362 with β.1 = v, (τ β * i + 1) :=
        Finset.sum_le_sum fun β _ => (Nat.ceil_lt_add_one (mul_nonneg (hτ β).1 hi)).le
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_one] at h1
      have h2 : (S.w076362.filter fun β => β.1 = v).card ≤ S.val v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have h3 := (hm.skel L S).1 v
      have h4 : ((S.w076362.filter fun β => β.1 = v).card : ℝ) ≤ S.d v + 2 := by
        exact_mod_cast (by omega : ((S.w076362.filter fun β => β.1 = v).card : ℤ) ≤ S.d v + 2)
      have h5 := mul_le_mul_of_nonneg_right (hd v) hi
      have w911673 : ∑ β ∈ S.w076362 with β.1 = v, (⌈τ β * i⌉₊ : ℤ) ≤ S.d v * i + S.d v + 2 := by
        exact_mod_cast (by linarith : ∑ β ∈ S.w076362 with β.1 = v, (⌈τ β * i⌉₊ : ℝ) ≤ S.d v * i + S.d v + 2)
      nlinarith
  let T : Finset (Σ _ : S.w931005, ℕ) := S.w076362.sigma fun β => Finset.Icc 1 ⌈τ β * i⌉₊
  let ψ : T → Fin r := fun p => φ ⟨(p.1.1, p.1.2), Finset.mem_sigma.1 p.2⟩
  have hψ : Function.Injective ψ := fun p p' h => by
    have := Prod.mk.inj (Subtype.ext_iff.1 (hφ h))
    exact Subtype.ext (Sigma.ext this.1 (heq_of_eq this.2))
  have w464261 : ∀ p : T, (i - p.1.2 : ℝ) * M.v113546 p.1.1 / 2 ≤ w553964 (b.1 (c (ψ p))) := fun p => by
    obtain ⟨s, hs, h⟩ := hl.lead (ψ p)
    have h' := w713276 ⟨(p.1.1, p.1.2), Finset.mem_sigma.1 p.2⟩
    exact hG L Ω F t ht hg X b S M hM hB _ (Finset.mem_sigma.1 p.2).1 a a' i _ (by omega) (by omega) s hs _ _
      ⟨hl.span ▸ Submodule.subset_span ⟨_, rfl⟩, (w843165 hl.on _).le⟩ (hl.size _).1 h h'.1 h'.2
  calc _ ≤ ∑ β ∈ S.w076362, ∑ N ∈ Finset.Icc 1 ⌈τ β * i⌉₊, (i - N : ℝ) * M.v113546 β / 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun β hβ => ?_
        have h := mul_le_mul_of_nonneg_right (w131507.v578396 (τ β) i (hτ β).1 (hτ β).2)
          (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1.le
        rw [← Finset.sum_div, ← Finset.sum_mul]
        linarith
    _ = ∑ p : T, (i - p.1.2 : ℝ) * M.v113546 p.1.1 / 2 := by
        rw [Finset.sum_sigma', Finset.sum_coe_sort T fun p => (i - p.2 : ℝ) * M.v113546 p.1 / 2]
    _ ≤ ∑ p : T, w553964 (b.1 (c (ψ p))) := Finset.sum_le_sum fun p _ => w464261 p
    _ = ∑ l ∈ Finset.univ.map ⟨ψ, hψ⟩, w553964 (b.1 (c l)) := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => w847496 (hl.size l).2

end w439130.w902588.v878938
