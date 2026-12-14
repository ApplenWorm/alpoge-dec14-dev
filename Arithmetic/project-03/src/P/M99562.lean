module
public import P.M35475
public import P.M52458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w536525 (hH : w763193) : w819823 ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith

private theorem w987489 (hH : w763193) : w819823 ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, w536525 hH] at h
  linarith

private theorem w517365 (hH : w763193) {a : K} (ha : a ≠ 0) : w819823 ![a⁻¹] = w819823 ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h

private theorem w576553 (hH : w763193) (a : K) {b : K} (hb : b ≠ 0) :
    w819823 ![a / b] ≤ w819823 ![a] + w819823 ![b] := by
  rw [div_eq_mul_inv, ← w517365 hH hb]
  exact (hH K).1 a b⁻¹

private theorem w242399 (hH : w763193) {ci w391106 bi w723868 : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : w391106 ≠ 0) (w521748 : bi ≠ 0) (hbj : w723868 ≠ 0) :
    |(k : ℝ)| * w819823 ![bi / w723868] ≤ w819823 ![ci * bi ^ k / (w391106 * w723868 ^ k)] + w819823 ![ci] + w819823 ![w391106] := by
  have h1 : w723868 ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : w391106 * w723868 ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / w723868) ^ k = ci * bi ^ k / (w391106 * w723868 ^ k) * (w391106 / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / w723868) k (div_ne_zero w521748 hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (w391106 * w723868 ^ k)) (w391106 / ci)
  have h4 := w576553 hH w391106 hci
  linarith

private theorem w838720 {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (w167635 : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have w296595 : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v w573381 =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr w573381⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v w573381
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU w573381)
    exact w296595 q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => w167635 v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (w296595 q)).symm

private theorem w852998 (hH : w763193) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    w655385 x ≤ ∑ q, 2 * w819823 ![g q] := by
  have w262360 : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have w579870 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * w819823 ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact w262360 v
    · rw [ite_eq_right h]
  unfold w655385
  refine le_trans (div_le_div_of_nonneg_right (w838720 _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) w579870) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v w573381
    rw [Function.mem_support] at w573381
    rw [Function.mem_mulSupport]
    intro h1
    exact w573381 (by simp [h1])
  · intro v w573381
    rw [Function.mem_support] at w573381
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at w573381
      obtain ⟨q, w094685⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left w094685]
      exact w573381
    · rw [ite_eq_right hex] at w573381
      exact absurd rfl w573381
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, w094685⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left w094685).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q

theorem w662029 {A : ℕ → ℕ → ℕ → ℕ} (hN : w518217 A) (hM : w864935)
    (hH : w763193) : w864747 A := by
  intro K _ _ d hd m c β k hβ hc hsum
  set y : Fin m → K := fun l => c l * β l ^ k with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hc
    funext l
    have h1 : c l * β l ^ k = 0 := congrFun h l
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (zpow_ne_zero k (hβ l))
  obtain ⟨I, hI2, w214098, w874610, w347240⟩ := hM K m y hsum hy0
  have w906234 : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    w214098 l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ w819823 ![a] := fun a => w355536 _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := w441119
  have w404670 : 0 ≤ ∑ l, (w819823 ![c l] + w819823 ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have w847779 : 0 ≤ (w181555 A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have w286148 : ∀ i j, i ≠ j → w819823 ![c i] + w819823 ![c j] ≤ ∑ l, (w819823 ![c l] + w819823 ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => w819823 ![c l] + w819823 ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, w379589⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [w379589]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [w379589]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, w906234 i hi, w906234 j hj, ?_⟩
    have hk : |(k : ℝ)| * w819823 ![β i / β j] ≤ w819823 ![y i / y j] + w819823 ![c i] + w819823 ![c j] :=
      w242399 hH k (w906234 i hi) (w906234 j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := w874610
      rw [w379589, Finset.sum_pair hij] at h
      exact h
    have w415551 : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (w214098 j hj)]
    rw [w415551, w987489 hH] at hk
    have hT : ∑ l, (w819823 ![c l] + w819823 ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (w819823 ![c l] + w819823 ![β l]) :=
      le_mul_of_one_le_left w404670 hm1
    have := w286148 i j hij
    linarith
  ·
    obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hIm : I.card ≤ m := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    have hnm : n < m := by omega
    let e : Fin (n + 1) ≃ I := (I.equivFinOfCardEq hn).symm
    let ι : Fin (n + 1) → Fin m := fun a => (e a : Fin m)
    have w337739 : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have w797730 : ∀ a, ι a ∈ I := fun a => (e a).2
    have w030415 : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have w591984 : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have w691744 : ∑ a, x a = 0 := (w030415 y).trans w874610
    have w474171 : w820413 x := by
      intro J w513829 w149917
      have w340300 : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) w337739.injOn).symm
      rw [w340300]
      apply w347240
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact w797730 a
        · intro w214820
          apply w149917
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [w214820]; exact w797730 a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact w337739 hba ▸ hb
      · exact w513829.image ι
    have hBN := hN n d 0 hn2 K hd x w691744 w474171
    have w254759 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [w254759] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact w906234 _ (w797730 a)
      · exact hβ _
    have hcov : ∀ v : FinitePlace K, (∃ a b, v (x a) ≠ v (x b)) →
        ∃ q, v (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q) ≠ 1 := by
      rintro v ⟨a, b, hab⟩
      by_contra hno
      push Not at hno
      have h1 : ∀ a, v (x a) = 1 := by
        intro a
        have hc1 : v (c (ι a)) = 1 := hno (Sum.inl a)
        have hb1 : v (β (ι a)) = 1 := hno (Sum.inr a)
        show v (c (ι a) * β (ι a) ^ k) = 1
        rw [map_mul, map_zpow₀, hc1, hb1, one_zpow, one_mul]
      exact hab (by rw [h1 a, h1 b])
    have hN1 : w655385 x ≤ 2 * ∑ l ∈ I, (w819823 ![c l] + w819823 ![β l]) := by
      refine (w852998 hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (w591984 fun l => w819823 ![c l] + w819823 ![β l])
    have w806241 : ∑ l ∈ I, (w819823 ![c l] + w819823 ![β l]) ≤ ∑ l, (w819823 ![c l] + w819823 ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (w337739 h)
    refine ⟨ι a0, ι a1, hij, w906234 _ (w797730 a0), w906234 _ (w797730 a1), ?_⟩
    have hk : |(k : ℝ)| * w819823 ![β (ι a0) / β (ι a1)] ≤
        w819823 ![x a0 / x a1] + w819823 ![c (ι a0)] + w819823 ![c (ι a1)] :=
      w242399 hH k (w906234 _ (w797730 a0)) (w906234 _ (w797730 a1)) (hβ _) (hβ _)
    have hyx : w819823 ![x a0 / x a1] ≤ v818239 x := (hH K).2.2.2.1 (n + 1) x a0 a1 (w214098 _ (w797730 a1))
    have hA : (A n d 0 : ℝ) ≤ w181555 A m d := by
      have h : A n d 0 ≤ w181555 A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have w911673 : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (w181555 A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have w821773 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * w655385 x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (w819823 ![c l] + w819823 ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) w821773
    have w376869 : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (w819823 ![c l] + w819823 ![β l]) := mul_nonneg (by linarith) w404670
    have := w286148 _ _ hij
    nlinarith

end w439130.v447140.v804606
