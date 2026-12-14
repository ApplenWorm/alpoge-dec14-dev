module
public import P.M49938

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open w439130.V.w121505.w997786
open Fintype (card)

namespace w864908

private lemma w387310 (hPL : v131027.w110534) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (w635797 : ℚ) (Λ : ℝ) (w373074 : w635797 ≠ 0)
    (hS : w943029 x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => w635797)) : w950587 x V U₁ Λ := by
  classical
  have habs : ∀ w t, w440787 w t = v131027.v485645 w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 w635797 w373074).1
  have w539228 : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (w440787 w w635797) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union w539228).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (w440787 w w635797) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin w539228, (hPL.2.2 w635797 w373074).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have w573381 : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [w573381]; exact hball ())
    have w303175 : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => w635797) =
        C () () * w635797 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [w303175, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < w440787 w w635797 := by rw [habs]; exact (v131027.v485645 w).pos w373074
    have w354342 : Real.exp (-(Real.log (w440787 w w635797) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / w440787 w w635797 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, w354342, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma w030674 (w842139 : w476389) (hPL : v131027.w110534) (hR : w311652)
    (w808111 : w051067) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (w350689 : 1 ≤ a) (w262360 : 𝒢.w131981 a X L 0)
    (w831488 : 𝒢.w131981 a X (L + 1 + w353121 a 1) 2) (hU : 𝒢.v502187 a X L f) (w736018 : 𝒢.v810589 X L b)
    (w285490 : w935068 f₀ g₀ b) (w221876 : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (w458507 : ∀ x, w563317 (f ∘ I) γ (b x) = w563317 f₀ g₀ (b x)) (w592256 : w700153 R f γ)
    (hγ : ∀ i, 𝒢.w799124 X L (γ i) ∧ (w440787 w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : w403795 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : w403795 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    w440787 w (ϑ * 𝒢.z.val (w563317 f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, w440787 w t = v131027.v485645 w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.w131981 a X L 2 := w594278 w831488 w073567 (by omega)
  have w108647 : ∀ x j, 𝒢.w799124 X L (b x (𝒢.T j)) := w736018.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have w029106 : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => w719015 (hfA l) (w029106 l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (w762679 hR hL2 (hU.2 l).1 (w108647 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have w993467 : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [w658649]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have w989310 : ∀ e : Fin r ⊕ Fin c → ℚ, w563317 f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [w631214]
    exact Finset.sum_eq_zero fun x _ => by rw [w640796, w285490.kernel, mul_zero]
  have w056241 : w563317 (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [w458507]; exact w285490.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero w056241
  have w380507 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := v422543 hR w262360 (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => w440787 w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have w052176 : 0 < w440787 w (𝒢.z.val (γ l)) :=
    (show 0 < w440787 w (𝒢.z.val (γ i₁)) by rw [habs]; exact (v131027.v485645 w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have w013595 : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at w052176
    exact lt_irrefl _ w052176
  have w718564 : γ l ≠ 0 := fun h => w013595 (by rw [h, v767216])
  have w793088 : (γ l)⁻¹ ∈ 𝒢.z.A := w719015 (w380507 l) w013595
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have w418684 : ∀ i, 𝒢.w799124 X (L + 1 + w353121 a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact w919850 hR hsa (by omega) hX w350689 (w781718 hX1 le_rfl (by omega) (hγ i).1)
      (w781289 hR w262360 (hγ l).1)
  have w911434 : ∀ i, g' i ∈ 𝒢.z.A := fun i => (w418684 i).1
  have w046167 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (w762679 hR w831488 (w418684 i) fun j => w781718 hX1 le_rfl (by omega) (w108647 x j)).1
  have w671473 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [v939105 (w380507 i) w793088, v122144 (w380507 l) w793088]
  have w105040 : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (w168609 e (fun x => b (.inl x)) fun x => w046167 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (w168609 e (fun x => b (.inl x)) fun x => hbf _ l).1
  have w477261 : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), w563317 (f ∘ I) γ d = w563317 f₀ g₀ d :=
    fun d hd => w157634 _ _ _ _ b w458507 hd
  have w441061 : ∀ e : Fin r ⊕ Fin c → ℚ, w563317 (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [w833404, w477261 _ (w993467 e), w989310, mul_zero]
  have w036682 : w563317 f₀ g₀ ⁅D, D'⁆ = γ l * w893584 (f ∘ I) g' D D' := by
    rw [← w842139 𝒢.K κ (f ∘ I) g' D D' (w441061 _) (w441061 _), w833404,
      w477261 _ (w285490.w867388 D (w993467 _) D' (w993467 _)), ← mul_assoc, mul_inv_cancel₀ w718564,
      one_mul]
  obtain ⟨w192025, w923906⟩ := w551734 (f ∘ I) g' D D' (w105040 _) (w105040 _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have w053551 : ∀ i, w440787 w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [w671473, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) w052176.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := w387739 (f ∘ I) g' _ w911434 (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [w441061, v767216] at this
    exact this.symm
  have w401429 : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(v082918 Finset.univ fun i => (w632637 (n i) (w911434 i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (w632637 (n i) (w911434 i)).2
  have w020689 : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [w740882]
    rw [(v082918 Finset.univ fun i => (w632637 (n i) (w105040 e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (w632637 (n i) (w105040 e i)).2
  have w421677 : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases w592256 l n hn with h0 | ⟨l', hl'⟩
    · have w918091 : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← w020689 n e, w918091, map_zero, v767216]
      · rw [← w020689 n e', w918091, map_zero, v767216]
    · have w033420 : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [w033420, w401429], by rw [w033420, w020689],
        by rw [w033420, w020689]⟩
  have w917417 := w808111 ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) w221876 w029106 hu hu' w053551
    (hk e) (hk e') w421677
  rw [w036682, v939105 (w380507 l) w192025, w923906, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ w440787 w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (v131027.v485645 w).nonneg _
  have hn2 : 0 ≤ w440787 w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (v131027.v485645 w).nonneg _
  cases w with
  | none =>
    have w336326 : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 w917417 hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log w336326]
  | some q =>
    refine (mul_le_mul h1 w917417 hn2 zero_le_one).trans ?_
    have w094685 : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases w569101 : q ∈ S
    · simp only [w569101, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact w094685
      · exact le_rfl
    · simp only [w569101, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q w569101) hc

private lemma w726331 (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (w306636 : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have w138051 : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast w306636
  have w463900 : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left w463900 (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have w694113 : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have w033666 : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, w694113, w033666]

end w864908

open w864908 in
theorem w537470 : w864908 := by
  intro w842139 hPL w091380 w489823 hR w257914 w808111 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S w743911 hU hU₀ hg₀ w736018
    w251804 w285490 w370961 w221876 w742125 w760459
  classical
  obtain ⟨hsa, w073567, hX, -⟩ := id w743911
  have w008460 : w563317 f₀ g₀ (b (.inr ())) ≠ 0 := w285490.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero w008460
  have hκ : card κ ≤ a := hU₀.1
  have w498617 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have w350689 : 1 ≤ a := by omega
  have hc1 : 1000 ≤ w353121 a 1 := by simp only [w353121, pow_one]; omega
  have w009678 : w353121 a 2 = w353121 a 1 * w353121 a 1 := by simp [w353121]; ring
  have w148024 : w353121 a 4 = w353121 a 1 * w353121 a 1 * (w353121 a 1 * w353121 a 1) := by simp [w353121]; ring
  have hc0 : w353121 a 0 = 1 := w231645 a
  have w528665 : ∀ M k, a ≤ M → M + w353121 a k ≤ L + w353121 a 4 → 𝒢.w131981 a X M k := fun M k ha hle =>
    w594278 w743911 ha hle
  have w619423 : w353121 a 1 * w353121 a 1 * 4 ≤ w353121 a 1 * w353121 a 1 * (w353121 a 1 * w353121 a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have w329059 : w353121 a 1 ≤ w353121 a 1 * w353121 a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + w353121 a 2 + 4 * w353121 a 1 with hN
  have hN2 : 𝒢.w131981 a X N 2 := w528665 N 2 (by omega) (by rw [hN, w009678, w148024]; nlinarith)
  have w812651 : 𝒢.w131981 a X (N + w353121 a 2) 0 :=
    w528665 _ 0 (by omega) (by rw [hN, hc0, w009678, w148024]; nlinarith)
  have w595136 : 𝒢.w131981 a X N 0 := w528665 _ 0 (by omega) (by rw [hN, hc0, w009678, w148024]; nlinarith)
  have hL2 : 𝒢.w131981 a X L 2 := w528665 L 2 w073567 (by rw [w009678, w148024]; nlinarith)
  have w262360 : 𝒢.w131981 a X L 0 := w528665 L 0 w073567 (by rw [hc0, w148024]; nlinarith)
  have w831488 : 𝒢.w131981 a X (L + 1 + w353121 a 1) 2 := w528665 _ 2 (by omega) (by rw [w009678, w148024]; nlinarith)
  have w108647 : ∀ x j, 𝒢.w799124 X L (b x (𝒢.T j)) := w736018.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (w762679 hR hL2 (hU.2 l).1 (w108647 x)).1
  have w391788 : ∀ i, 𝒢.w799124 X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := w251804.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.w581994 (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.w581994 (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.w581994 (b ∘ .inr) f with hU₁
  have hrows : 𝒢.w581994 b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.w581994 (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have w058519 : 𝒢.w799124 X N (w563317 f₀ g₀ (b (.inr ()))) :=
    w653183 hR hsa w073567 hX w350689 hκ hL2 w391788 hg₀ (w108647 _)
  have w667915 : ϑ * 𝒢.z.val (w563317 f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero w370961 (v422543 hR w595136 w058519 w008460)
  have w510611 : w950587 x (fromRows V W) U₁ Λ := by
    refine w387310 hPL x _ U₁ _ Λ w667915 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (w563317 f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (w563317 f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [w285490.kernel, v767216]
      · rfl
    rw [← hrows, ← hθ]
    exact w742125
  obtain ⟨w427199, w245137⟩ : ∃ w427199 : Matrix (Fin c) (Fin c) 𝒢.K,
      w427199 = Matrix.of fun i j => w563317 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have w892581 : ∀ i j, 𝒢.w799124 X N (w427199 i j) := fun i j => by
    rw [w245137, of_apply, w842139 𝒢.K κ f₀ g₀ _ _ (w285490.kernel _) (w285490.kernel _)]
    exact w932621 hR hsa w073567 hX w350689 hκ hL2 w391788 hg₀ (w108647 _) (w108647 _)
  have w820174 : ∀ i j, w427199 i j ∈ 𝒢.z.A := fun i j => (w892581 i j).1
  have w296507 := ((w257914 ℚ 𝒢 a X N hN2).2.1 (Fin c) w427199 (by simp only [Fintype.card_fin]; omega) w892581).1
  have w552294 : 𝒢.z.val w427199.det ≠ 0 := v422543 hR w812651 w296507 (by rw [w245137]; exact w285490.w783438)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (w427199 i j) :=
    ⟨_, rfl⟩
  have w907695 : B.det ≠ 0 := by
    have : B = ϑ • w427199.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← w722807 w427199 w820174]
    exact mul_ne_zero (pow_ne_zero _ w370961) w552294
  have w619250 : ∀ (w144888 : Fin r → ℚ) (y : Fin c → ℚ),
      w144888 ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim w144888 y x • b (.inl x)) (f l)) := by
    intro w144888 y
    funext l
    rw [(w168609 (Sum.elim w144888 y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.w581994, vecMul, dotProduct, Fintype.sum_sum_type]
  have w623360 : ∀ (w144888 w307732 : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (w563317 f₀ g₀
        ⁅∑ x, Sum.elim w144888 y x • b (.inl x), ∑ x, Sum.elim w307732 y' x • b (.inl x)⁆) := by
    intro w144888 w307732 y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * w427199 i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * w427199 i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (w427199 i j)) := fun i => by
      obtain ⟨hm, w573381⟩ := v082918 Finset.univ fun j =>
        (w659562 (y i) (w659562 (y' j) (w820174 i j)).1).1
      refine ⟨hm, w573381.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(w659562 _ (w659562 (y' j) (w820174 i j)).1).2,
        (w659562 _ (w820174 i j)).2]
    have hM : ∀ i j, w427199 i j = w563317 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [w245137, of_apply]
    rw [w638336 f₀ g₀ b w285490.radical]
    simp only [← hM]
    rw [(v082918 Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set w296653 : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with w570351
  have w910065 : (Function.support (w296653 ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [w570351, h'])
  have w213324 : (Function.support w296653).Finite := by
    refine ((w910065.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have w285511 : ∑ᶠ w, w296653 w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option w910065, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [w570351, h'])]
    simp only [w570351, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (w144888 w307732 : Fin r → ℚ) (y y' : Fin c → ℚ), w403795 w 1 x (w144888 ᵥ* V + y ᵥ* W) →
      w403795 w 1 x (w307732 ᵥ* V + y' ᵥ* W) → w440787 w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (w296653 w) := by
    intro w w144888 w307732 y y' hu hu'
    obtain ⟨I, γ, w458507, w592256, hγ⟩ := w760459 w
    rw [w619250] at hu hu'
    rw [w623360 w144888 w307732 y y']
    exact w030674 w842139 hPL hR w808111 hsa w073567 hX w350689 w262360 w831488 hU w736018 w285490 w221876 w I γ w458507 w592256 hγ _ _
      hu hu'
  have w869837 := w489823 ι (Fin r) (Fin c) x V W B w296653 w907695 w213324 hbound
  have w081924 := w091380 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact w251804) w510611 w869837
  rw [htarget]
  refine w764538 w081924 ?_
  rw [w285511]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact w726331 a r c (card κ) Λ _ hκ w498617 hcard

end w439130.V.w121505
