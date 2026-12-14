module
public import P.M91418
public import P.M72177
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w867066
open MvPolynomial w439130.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem w786411 {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem w910200 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem w688653 (Φ : ω.w126505 o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.v080867 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [w910200, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.w164313, w473788.v080867, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem w479612 (Φ : ω.w126505 o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.v080867 a o ξ D ∈ (algebraMap k K).range) (j : Fin Φ.n) :
    Φ.D.repr D j ∈ (algebraMap k K).range := by
  choose c hc using hD
  exact w786411 Φ.independent _ c (fun a => by rw [hc a, w688653 Φ D a]) j

private theorem w593851 (O : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ O) (c : k) {x : K}
    (hx : x ∈ O.nonunits) : c • x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hk c))) hx

private theorem w483753 (Φ : ω.w126505 o ξ) (u : List (Fin Φ.n)) (j : Fin Φ.n) (x : K) :
    w154780 Φ (u ++ [j]) x = w154780 Φ u (Φ.D j x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, w392915, w392915, ih]

private theorem w485790 (Φ : ω.w126505 o ξ) (O : ValuationSubring K)
    (hk : ∀ c, algebraMap k K c ∈ O) {x : K} (hx : ∀ u, w154780 Φ u x ∈ O.nonunits) (w : List (Derivation k K K))
    (hw : ∀ D ∈ w, ∀ a, ω.v080867 a o ξ D ∈ (algebraMap k K).range) (u : List (Fin Φ.n)) :
    w154780 Φ u (w.foldr (fun D f => D f) x) ∈ O.nonunits := by
  induction w generalizing u with
  | nil => exact hx u
  | cons D w ih =>
    have ih' := ih fun D' hD' => hw D' (List.mem_cons_of_mem _ hD')
    choose d hd using w479612 Φ D (hw D (by simp))
    have w215061 : ∀ y, D y = ∑ j, d j • Φ.D j y := fun y => by
      conv_lhs => rw [← Φ.D.sum_repr D]
      simp only [w910200, Derivation.smul_apply, ← hd, Algebra.smul_def, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [List.foldr_cons, w215061, map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul, ← w483753]
      exact w593851 O hk _ (ih' _)

private def v371670 (Φ : ω.w126505 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (b : Fin (r + 1)) : Fin (r + 1) ⊕ (ι' × List (Fin Φ.n)) → K :=
  Sum.elim (fun l => ξ l / ξ b) fun p => w154780 Φ p.2 (w626054 ξ σ b p.1)

private theorem w234314 (Φ : ω.w126505 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.w524619 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (T : Finset (ι' × List (Fin Φ.n))) (c : ι' × List (Fin Φ.n) → K),
      (∀ p, c p ∈ Algebra.adjoin k (Set.range (v371670 Φ σ b))) ∧
      ∑ p ∈ T, c p * v371670 Φ σ b (Sum.inr p) = 1 := by
  set S := Algebra.adjoin k (Set.range (v371670 Φ σ b))
  have hmem : ∀ v, v371670 Φ σ b v ∈ S := fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let y : ι' × List (Fin Φ.n) → S.toSubring := fun p => ⟨_, hmem (Sum.inr p)⟩
  have h1 : (1 : S.toSubring) ∈ Ideal.span (Set.range y) := by
    by_contra h
    obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span (Set.range y))
      fun h' => h (by rw [h']; exact Submodule.mem_top)
    have hk : ∀ c, algebraMap k K c ∈ B := fun c => hAB (S.algebraMap_mem c)
    obtain ⟨i, w, hw, w573381⟩ := hσ B b hk hb fun l => hAB (hmem (Sum.inl l))
    have h2 := w485790 Φ B hk (x := w626054 ξ σ b i)
      (fun u => hsub ⟨y (i, u), Ideal.subset_span ⟨(i, u), rfl⟩, rfl⟩) w hw []
    rw [w446241, ValuationSubring.mem_nonunits_iff] at h2
    exact not_le.mpr h2 w573381
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support, fun p => c p, fun p => (c p).2, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Finsupp.sum, y] using this

private theorem w701472 {F : Type} [Field F] (z : v294081 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∑ i ∈ s, g i ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  refine ⟨sum_mem h, ?_⟩
  rw [← Finset.sum_coe_sort s g, w874488.v798222.v082918 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.sum_coe_sort s fun i => z.val (g i)

private theorem v025067 {F : Type} [Field F] (z : v294081 K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∏ i ∈ s, g i ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  refine ⟨prod_mem h, ?_⟩
  rw [← Finset.prod_coe_sort s g, w874488.v798222.w427006 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.prod_coe_sort s fun i => z.val (g i)

private theorem w402103 {σ' : Type} (gen : σ' → K) (P : MvPolynomial σ' k) {F : Type} [Field F]
    (z : v294081 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (hgen : ∀ v ∈ P.vars, gen v ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcs : ∀ m ∈ P.support, w (z.val (algebraMap k K (P.coeff m))) ≤ μ)
    (h1 : ∀ v ∈ P.vars, w (z.val (gen v)) ≤ 1) :
    aeval gen P ∈ z.A ∧ w (z.val (aeval gen P)) ≤ P.support.card * μ ∧
      (IsNonarchimedean w → w (z.val (aeval gen P)) ≤ μ) := by
  classical
  have w329077 : ∀ m ∈ P.support, ∀ v ∈ m.support, v ∈ P.vars := fun m hm v w573381 => (mem_vars v).mpr ⟨m, hm, w573381⟩
  set t : (σ' →₀ ℕ) → K := fun m => algebraMap k K (P.coeff m) * ∏ v ∈ m.support, gen v ^ m v with w467053
  have hP : aeval gen P = ∑ m ∈ P.support, t m := by simp only [aeval_def, eval₂_eq, t]
  have ht : ∀ m ∈ P.support, t m ∈ z.A ∧ w (z.val (t m)) ≤ μ := by
    intro m hm
    obtain ⟨w527694, w710571⟩ := v025067 z m.support (fun v => gen v ^ m v)
      fun v w573381 => pow_mem (hgen v (w329077 m hm v w573381)) _
    refine ⟨mul_mem (hk _) w527694, ?_⟩
    rw [w467053, w874488.v798222.v939105 z (hk _) w527694, w710571, map_mul, map_prod]
    refine (mul_le_mul (hcs m hm) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun v w573381 => ?_)
      (Finset.prod_nonneg fun _ _ => w.nonneg _) hμ).trans (mul_one μ).le
    rw [w874488.v798222.v855644 z (hgen v (w329077 m hm v w573381)), map_pow]
    exact pow_le_one₀ (w.nonneg _) (h1 v (w329077 m hm v w573381))
  obtain ⟨w387345, w401429⟩ := w701472 z P.support t fun m hm => (ht m hm).1
  rw [hP]
  refine ⟨w387345, ?_, fun hna => ?_⟩
  · rw [w401429]
    calc _ ≤ ∑ m ∈ P.support, w (z.val (t m)) := w.sum_le _ _
      _ ≤ ∑ _m ∈ P.support, μ := Finset.sum_le_sum fun m hm => (ht m hm).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [w401429]
    rcases P.support.eq_empty_or_nonempty with he | w713276
    · rw [he, Finset.sum_empty, map_zero]
      exact hμ
    · obtain ⟨m, hm, hle⟩ := hna.finset_image_add_of_nonempty (fun m => z.val (t m)) w713276
      exact hle.trans (ht m hm).2

theorem w131308 (Φ : ω.w126505 o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.w524619 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (Y : Finset (ι' × List (Fin Φ.n))) (𝒢 : Finset K) (cs : Finset k) (M : ℕ),
      ∀ (F : Type) [Field F] (z : w439130.V.v294081 K F), (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ cs, w (z.val (algebraMap k K c)) ≤ μ) →
      (∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∃ y ∈ Y, 1 ≤ M * μ * w (z.val (w154780 Φ y.2 (w626054 ξ σ b y.1))) ∧
        (IsNonarchimedean w → 1 ≤ μ * w (z.val (w154780 Φ y.2 (w626054 ξ σ b y.1)))) := by
  classical
  obtain ⟨T, c, w234599, hc1⟩ := w234314 Φ σ hσ b hb
  set gen := v371670 Φ σ b
  have hP : ∀ p, ∃ P : MvPolynomial (Fin (r + 1) ⊕ (ι' × List (Fin Φ.n))) k, aeval gen P = c p := fun p => by
    have := w234599 p
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hP
  refine ⟨T ∪ T.biUnion fun p => (P p).vars.toRight,
    T.image (fun p => gen (Sum.inr p)) ∪ T.biUnion (fun p => (P p).vars.image gen),
    T.biUnion (fun p => (P p).support.image (P p).coeff), 1 + ∑ p ∈ T, (P p).support.card, ?_⟩
  intro F _ z h𝒢 hk w μ hμ hcs hξ
  have hM : (1 : ℝ) ≤ ((1 + ∑ p ∈ T, (P p).support.card : ℕ) : ℝ) := by
    push_cast
    linarith [(Finset.sum_nonneg fun p _ => Nat.cast_nonneg (P p).support.card :
      (0 : ℝ) ≤ ∑ p ∈ T, ((P p).support.card : ℝ))]
  have hgA : ∀ p ∈ T, ∀ v ∈ (P p).vars, gen v ∈ z.A := fun p hp v w573381 =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ w573381⟩))
  have hyA : ∀ p ∈ T, gen (Sum.inr p) ∈ z.A := fun p hp =>
    h𝒢 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  by_cases w619423 : ∃ p ∈ T, ∃ q ∈ (P p).vars.toRight, 1 ≤ w (z.val (gen (Sum.inr q)))
  · obtain ⟨p, hp, q, hq, h1⟩ := w619423
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩), ?_, fun _ => ?_⟩
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) (one_le_mul_of_one_le_of_one_le hM hμ))
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) hμ)
  push_neg at w619423
  have w725008 : ∀ p ∈ T, ∀ v ∈ (P p).vars, w (z.val (gen v)) ≤ 1 := by
    intro p hp v w573381
    cases v with
    | inl l => exact hξ l
    | inr q => exact (w619423 p hp q (Finset.mem_toRight.mpr w573381)).le
  have hbound : ∀ p ∈ T, c p ∈ z.A ∧ w (z.val (c p)) ≤ (P p).support.card * μ ∧
      (IsNonarchimedean w → w (z.val (c p)) ≤ μ) := fun p hp => by
    rw [← hP p]
    exact w402103 gen (P p) z hk (hgA p hp) w (by linarith)
      (fun m hm => hcs _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)) (w725008 p hp)
  have hsum := w701472 z T (fun p => c p * gen (Sum.inr p)) fun p hp => mul_mem (hbound p hp).1 (hyA p hp)
  rw [hc1, w874488.v798222.v511997] at hsum
  have w220495 : ∀ p ∈ T, z.val (c p * gen (Sum.inr p)) = z.val (c p) * z.val (gen (Sum.inr p)) := fun p hp =>
    w874488.v798222.v939105 z (hbound p hp).1 (hyA p hp)
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hc1
  obtain ⟨q, w679150, w765190⟩ := T.exists_max_image (fun p => w (z.val (gen (Sum.inr p)))) hT
  have w313712 : (1 : ℝ) = w (∑ p ∈ T, z.val (c p * gen (Sum.inr p))) := by rw [← hsum.2, map_one]
  refine ⟨q, Finset.mem_union_left _ w679150, ?_, fun hna => ?_⟩
  · have h1 : (1 : ℝ) ≤ (∑ p ∈ T, ((P p).support.card : ℝ)) * μ * w (z.val (gen (Sum.inr q))) := by
      rw [Finset.sum_mul, Finset.sum_mul, w313712]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [w220495 p hp, map_mul]
      exact mul_le_mul (hbound p hp).2.1 (w765190 p hp) (w.nonneg _) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (w.nonneg _))
    push_cast
    linarith
  · obtain ⟨p, hp, hle⟩ := hna.finset_image_add_of_nonempty (fun p => z.val (c p * gen (Sum.inr p))) hT
    rw [w313712]
    refine hle.trans ?_
    rw [w220495 p hp, map_mul]
    exact mul_le_mul ((hbound p hp).2.2 hna) (w765190 p hp) (w.nonneg _) (by linarith)

end w867066
end w387988.w430892
