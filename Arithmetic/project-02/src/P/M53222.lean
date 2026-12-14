import P.M30599

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206

section value
variable {R : Type} [CommRing R]

private lemma w833105 (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ))).Finite := by
  refine (Set.finite_Iic (-z.order).toNat).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-z.order); omega))

private lemma w631683 (p : ℕ → R) (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ)) * p l).Finite :=
  (w833105 z).subset (Function.support_mul_subset_left _ _)

private lemma w127389 (p : ℕ → R) (u v : R⸨X⸩) : v080867 p (u + v) = v080867 p u + v080867 p v := by
  unfold v080867
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (w631683 p u) (w631683 p v)

private lemma w541129 (p : ℕ → R) (r : R) (u : R⸨X⸩) : v080867 p (r • u) = r * v080867 p u := by
  unfold v080867
  rw [mul_finsum' _ _ (w631683 p u)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private lemma w732315 {S : Type} [CommRing S] (φ : R →+* S) (p : ℕ → R) (z : R⸨X⸩) :
    φ (v080867 p z) = v080867 (φ ∘ p) (z.map φ) := by
  unfold v080867
  rw [show φ (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) = φ.toAddMonoidHom (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) from rfl,
    AddMonoidHom.map_finsum _ (w631683 p z)]
  simp

end value

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {g : ℕ}

private def v905534 (p : ℕ → K) : O⸨X⸩ →ₗ[O] K where
  toFun z := v080867 p (z.map (algebraMap O K))
  map_add' u v := by
    rw [← w127389]; congr 1; ext n; simp
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, ← w541129]; congr 1; ext n; simp [Algebra.smul_def]

private lemma w342836 (p : ℕ → K) (z : O⸨X⸩) :
    v905534 p z = v080867 p (z.map (algebraMap O K)) := rfl

private lemma w251521 (u v : O⸨X⸩) :
    (u * v).map (algebraMap O K) = u.map (algebraMap O K) * v.map (algebraMap O K) :=
  HahnSeries.map_mul (algebraMap O K).toNonUnitalRingHom

private lemma w090890 (D : w569116 O g) (hD : D.v225906) :
    (D.ring : Set O⸨X⸩) ⊆ Submodule.span O (Set.range D.f) := by
  have hmul : ∀ x y : O⸨X⸩, x ∈ Submodule.span O (Set.range D.f) → y ∈ Submodule.span O (Set.range D.f) →
      x * y ∈ Submodule.span O (Set.range D.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hD.mul i j
      | zero => simp
      | add u v _ _ hu w573381 => rw [mul_add]; exact Submodule.add_mem _ hu w573381
      | smul r u _ hu =>
        rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
        exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u v _ _ hu w573381 => rw [add_mul]; exact Submodule.add_mem _ hu w573381
    | smul r u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]
      exact Submodule.smul_mem _ _ hu
  have w313712 : (1 : O⸨X⸩) ∈ Submodule.span O (Set.range D.f) :=
    hD.one ▸ Submodule.subset_span ⟨0, rfl⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r w313712
    rw [← HahnSeries.C_mul_eq_smul, mul_one] at h
    have e : algebraMap O O⸨X⸩ r = HahnSeries.C r := by rw [HahnSeries.algebraMap_apply']; simp
    rw [SetLike.mem_coe, e]
    exact h
  | add u v _ _ hu w573381 => exact Submodule.add_mem _ hu w573381
  | mul u v _ _ hu w573381 => exact hmul u v hu w573381

private lemma w537642 (D : w569116 O g) (hD : D.v225906) (c : ℕ →₀ O) {i : ℕ} (hi : i ∉ D.w658876) :
    (c.sum fun l r => r • D.f l).coeff (-(i : ℤ)) = c i := by
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hD.w730648 i hi i hi]; simp
  · intro l _ hli
    by_cases hl : l ∈ D.w658876
    · simp [hD.zero l hl]
    · rw [hD.w730648 l hl i hi]; simp [Ne.symm hli]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma w024474 (D : w569116 O g) (hD : D.v225906) {z : O⸨X⸩} (hz : z ∈ Submodule.span O (Set.range D.f))
    {j : ℕ} (hj : 2 * g ≤ j) (h : ∀ i, j ≤ i → z.coeff (-(i : ℤ)) = 0) :
    z ∈ Submodule.span O (D.f '' Set.Iio j) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hg : l ∉ D.w658876 := fun hg => by have := (hD.range l hg).2; omega
    have := h l (not_lt.mp hl)
    rw [w537642 D hD c hg] at this
    simp [this]

private lemma w231688 [Nontrivial O] {k : ℕ} {y : O⸨X⸩} (hy : w371391 k y) :
    y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have w713276 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have hle := HahnSeries.order_le_of_coeff_ne_zero w713276
  have w112245 : -(k : ℤ) ≤ y.order := by
    by_contra h'
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero w713276))
      (hy.2 _ (not_le.mp h'))
  have ho : y.order = -(k : ℤ) := le_antisymm hle w112245
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hy.1]⟩

private lemma w558704 [Nontrivial O] {k m : ℕ} {y w : O⸨X⸩} (hy : w371391 k y) (hw : w371391 m w) :
    w371391 (k + m) (y * w) := by
  obtain ⟨hyo, w352298⟩ := w231688 hy
  obtain ⟨hwo, hwl⟩ := w231688 hw
  have h1 : y.leadingCoeff * w.leadingCoeff ≠ 0 := by rw [w352298, hwl, one_mul]; exact one_ne_zero
  have ho := HahnSeries.order_mul_of_ne_zero h1
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho, hyo, hwo]; push_cast at hn ⊢; omega)⟩
  have := HahnSeries.coeff_mul_order_add_order y w
  rw [hyo, hwo, w352298, hwl, one_mul] at this
  push_cast
  rwa [neg_add]

private lemma w887295 (D : w569116 O g) (hD : D.v225906) {k : ℕ} (hk : 2 * g ≤ k) : w371391 k (D.f k) := by
  have hg : ∀ i, 2 * g ≤ i → i ∉ D.w658876 := fun i hi hg => by have := (hD.range i hg).2; omega
  refine ⟨by rw [hD.w730648 k (hg k hk) k (hg k hk)]; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [hD.w730648 k (hg k hk) i (hg i (by omega))]
  simp only [ite_eq_right_iff]
  omega

theorem w739381 : w726432 := by
  intro _ _ O K _ _ _ _ _ _ g a D p y hD hP ha hy w295639 w107972
  classical
  set φ := algebraMap O K
  have hinj : Function.Injective φ := IsFractionRing.injective O K
  have hf : ∀ l, v905534 p (D.f l) = p l := by
    intro l
    have h1 : (D.map φ).f 0 = 1 := by
      show (D.f 0).map φ = 1
      rw [hD.one]; ext n; simp [HahnSeries.coeff_one, apply_ite φ]
    have := hP.2.2 l 0
    rw [hP.1, mul_one, h1, mul_one] at this
    rw [w342836, this]; rfl
  have hff : ∀ l k, v905534 p (D.f l * D.f k) = p l * p k := by
    intro l k
    rw [w342836, w251521, hP.2.2 l k]; rfl
  have w962138 : ∀ k, ∀ z ∈ Submodule.span O (Set.range D.f), v905534 p (z * D.f k) = v905534 p z * p k := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [hff, hf]
    | zero => simp
    | add u v _ _ hu w573381 => rw [add_mul, map_add, map_add, hu, w573381, add_mul]
    | smul r u _ hu =>
      have e : r • u * D.f k = r • (u * D.f k) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]
      rw [e, map_smul, map_smul, hu, smul_mul_assoc]
  have w477261 : ∀ s : Set ℕ, ∀ z ∈ Submodule.span O (D.f '' s),
      v905534 p z ∈ Submodule.span O (p '' s) := by
    intro s z hz
    have := Submodule.mem_map_of_mem (f := v905534 p) hz
    rw [Submodule.map_span, Set.image_image] at this
    simpa only [hf] using this
  obtain ⟨o, ho⟩ := w107972
  have w013518 := w090890 D hD hy
  have hy' : v905534 p y = φ o := ho.symm
  set m := a + 2 * g
  set N := Submodule.span O (p '' Set.Iio m)
  have w264725 : ∀ j, p j ∈ N := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < m
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hk : 2 * g ≤ j - a := by omega
      have hmono := w558704 w295639 (w887295 D hD hk)
      rw [show a + (j - a) = j by omega] at hmono
      have w316654 := w887295 D hD (show 2 * g ≤ j by omega)
      set z := D.f j - y * D.f (j - a)
      have hz : z ∈ Submodule.span O (Set.range D.f) :=
        Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (w090890 D hD (Subalgebra.mul_mem _ hy (Algebra.subset_adjoin ⟨j - a, rfl⟩)))
      have hz' : z ∈ Submodule.span O (D.f '' Set.Iio j) := by
        refine w024474 D hD hz (by omega) fun i hi => ?_
        rcases hi.lt_or_eq with hi | rfl
        · rw [HahnSeries.coeff_sub, w316654.2 _ (by omega), hmono.2 _ (by omega), sub_zero]
        · rw [HahnSeries.coeff_sub, w316654.1, hmono.1, sub_self]
      have hle : Submodule.span O (p '' Set.Iio j) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨l, hl, rfl⟩; exact ih l hl)
      have e : p j = v905534 p z + o • p (j - a) := by
        rw [map_sub, hf, mul_comm y, ← mul_comm, w962138 _ y w013518, hy', Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.add_mem _ (hle (w477261 _ z hz')) (Submodule.smul_mem _ _ (ih _ (by omega)))
  have hrange : Submodule.span O (Set.range p) ≤ N :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact w264725 l)
  have w362117 : ∀ j, ∀ x ∈ N, p j • x ∈ N := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, _, rfl⟩ := hx
      rw [smul_eq_mul, ← hff]
      have h := w477261 Set.univ _ (show D.f j * D.f l ∈ Submodule.span O (D.f '' Set.univ) by
        rw [Set.image_univ]; exact w090890 D hD (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨j, rfl⟩) (Algebra.subset_adjoin ⟨l, rfl⟩)))
      rw [Set.image_univ] at h
      exact hrange h
    | zero => simp
    | add u v _ _ hu w573381 => rw [smul_add]; exact Submodule.add_mem _ hu w573381
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  have hint : ∀ j, IsIntegral O (p j) := by
    intro j
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span ((Set.finite_Iio m).image p)) (p j) (w362117 j)
    intro hbot
    have h0 : p 0 ∈ N := w264725 0
    rw [hbot, Submodule.mem_bot, hP.1] at h0
    exact one_ne_zero h0
  choose p₀ hp₀ using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hp : φ ∘ p₀ = p := funext hp₀
  refine ⟨p₀, ⟨hinj ?_, fun j hj => hinj ?_, fun a' b' => hinj ?_⟩, hp⟩
  · rw [hp₀, hP.1, map_one]
  · rw [hp₀, hP.2.1 j hj, map_zero]
  · rw [map_mul, hp₀, hp₀, w732315, hp, hP.2.2 a' b', w251521]; rfl

end w439130.w705092.w494574.w911996
