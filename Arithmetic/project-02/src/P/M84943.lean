import P.M83051

namespace w439130.w902588

open scoped Classical

namespace w991311

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem w221478 (Q : w877358 k F) : v211053.v957260 (Finsupp.single Q 1 : v211053 k F) = 1 := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

private theorem w963254 (E : v211053 k F) (Q : w877358 k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem w736762 (E : v211053 k F) (Q : w877358 k F) :
    (E - Finsupp.single Q 1 : v211053 k F) Q = E Q - 1 := by
  simp

private theorem w796531 (E : v211053 k F) {P Q : w877358 k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : v211053 k F) P = E P := by
  simp [Ne.symm h]

variable [w030724 k F]

private theorem w895691 (hN : w754131) (hI : w312677) (E : v211053 k F) (Q : w877358 k F)
    (h : 2 * (w236986 k F : ℤ) ≤ E.v957260) : ∃ f ∈ w169090 k E, f ∉ w169090 k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have w214820 : w169090 k E = w169090 k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (w916034 hI (w963254 E Q))
  have := hN k F E Q h
  rw [← w214820] at this
  omega

private theorem w854439 (hI : w312677) {E : v211053 k F} {Q : w877358 k F} {f : F}
    (hf : f ∈ w169090 k E) (hn : f ∉ w169090 k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.v121985 f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra w713276
    apply hP
    rw [w796531 E w713276]
    exact hf P
  subst hPQ
  have w029106 : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨w029106, ?_⟩
  have h1 := (P.w428718 w029106).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : v211053 k F) P) ≤ P.v121985 f) := fun h => hP (Or.inr h)
  rw [w736762] at h2
  omega

private theorem w944110 (hN : w754131) (hI : w312677) (hM : w458836) (E : v211053 k F)
    (hE : 2 * (w236986 k F : ℤ) + 1 ≤ E.v957260) {Q₁ Q₂ : w877358 k F} (w713276 : Q₁ ≠ Q₂) :
    ∃ q ∈ w169090 k E, ∃ q' ∈ w169090 k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.v121985 (q / q') ∧ Q₂.v121985 (q / q') ≤ -1 := by
  have hd : ∀ Q : w877358 k F, 2 * (w236986 k F : ℤ) ≤ (E - Finsupp.single Q 1).v957260 := by
    intro Q
    rw [v211053.w670036, w221478]
    omega
  obtain ⟨q, hq, w516914⟩ := w895691 hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := w895691 hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨w190203, w423175⟩ := w854439 hI hq w516914
  obtain ⟨w363424, w651868⟩ := w854439 hI hq' hqn'
  rw [w796531 E (Ne.symm w713276)] at w423175
  rw [w796531 E w713276] at w651868
  have w094685 := (Q₁.w428718 w190203).mp (((hI k F _ q).mp hq) Q₁)
  have w801041 := (Q₂.w428718 w363424).mp (((hI k F _ q').mp hq') Q₂)
  rw [w736762] at w094685 w801041
  refine ⟨q, w916034 hI (w963254 E Q₁) hq, q', w916034 hI (w963254 E Q₂) hq',
    w190203, w363424, ?_, ?_⟩
  · rw [Q₁.w620740 hM w190203 w363424]
    omega
  · rw [Q₂.w620740 hM w190203 w363424]
    omega

private theorem w426708 (w883164 : w653838) (w512847 : w660009) (hM : w458836) (hA : w290944)
    (hC : w620385) : Infinite (w877358 k F) := by
  obtain ⟨x, hx, -⟩ := (w030724.w059386 (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := w030724.w026728 (F := F)
  have w579418 : ∀ c : k, ∃ P : w877358 k F, P.v494659 1 (x - algebraMap k F c) := by
    intro c
    have w713276 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero w713276
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, w795580⟩ := w883164 k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (v964276 k (x - algebraMap k F c)⁻¹).w438562 := by
      rw [w795580]
      exact_mod_cast hpos
    by_contra w264725
    push Not at w264725
    have hz : (v964276 k (x - algebraMap k F c)⁻¹).w438562 = 0 := by
      unfold v211053.w438562 Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := w264725 P
      rw [v432712 w512847 hy0 P, P.w926864 hM w713276]
      rw [P.w428718 w713276, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using w579418
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').w305260 hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').w493646 hC h3)).symm

end w991311

open w991311 in
theorem w416092 : w203066 := by
  intro _ w730030 _ hN hSub hSR w298347 hH w883164 hI w512847 hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have w795580 : 2 * (w236986 k F : ℤ) + 1 ≤ (n • Φ.K + 0).v957260 := by
    rw [add_zero, v211053.w276862, w730030 k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (w877358 k F) := w426708 w883164 w512847 hM hA hC
  have hsep : ∀ Q₁ Q₂ : w877358 k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.v121985 f ∧ Q₂.v121985 f ≤ -1 := by
    intro Q₁ Q₂ w713276
    obtain ⟨q, hq, q', hq', w190203, w363424, h1, h2⟩ := w944110 hN hI hM _ w795580 w713276
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', w363424, rfl⟩,
      div_ne_zero w190203 w363424, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (w877358 k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (w877358 k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, w524057, w029106, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at w524057
    obtain ⟨c, rfl⟩ := w524057
    have hc : c ≠ 0 := by
      rintro rfl
      exact w029106 (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨w916902, hfin⟩ := hSub k F L hbot
  have := w916902
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.v746011 L)
  have w869645 : Q ∈ T := (hT Q).1 rfl
  have w092302 : Q.w444202 L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, w435889, w713276⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have w857782 : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨w869645, h⟩
    rw [w857782, Finset.sum_singleton, w092302] at hsum
    omega
  obtain ⟨f, w524057, w029106, h1, h2⟩ := hsep Q Q₂ w713276.symm
  have w260546 : (⟨f, w524057⟩ : L) ≠ 0 := fun h => w029106 (congrArg Subtype.val h)
  have r1 := w298347 k L F Q ⟨f, w524057⟩ w260546
  have r2 := w298347 k L F Q₂ ⟨f, w524057⟩ w260546
  rw [(hT Q₂).2 w435889] at r2
  have w428092 : algebraMap L F ⟨f, w524057⟩ = f := rfl
  rw [w428092] at r1 r2
  rw [w092302] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.w444202 L : ℤ) := Int.natCast_nonneg _
  nlinarith

end w439130.w902588
