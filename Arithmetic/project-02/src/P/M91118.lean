import P.M96894
import P.M53579

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential w285463 TopologicalSpace
open scoped TensorProduct

namespace w474720
open IsLocalRing v861911

theorem w477239 (g : ℕ) (s : ℝ) : w159855 g s = w687699 g s := by
  unfold w159855 w687699
  refine if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl ?_
  ring

theorem w423101 {g : ℕ} (hg : 2 ≤ g) {s s' : ℝ} (h : s ≤ s') : w687699 g s ≤ w687699 g s' := by
  have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold w687699
  split_ifs with h1 h3 h3
  · linarith
  · have : ((g : ℝ) - 1) ^ 2 / (3 * s') ≤ g - 1 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · linarith
  · have : ((g : ℝ) - 1) ^ 2 / (3 * s') ≤ ((g : ℝ) - 1) ^ 2 / (3 * s) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    linarith

variable {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A E]
  [IsFractionRing A E] {C : w285463 E} [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳}

omit [Algebra A C.field] [IsScalarTower A E C.field] in
theorem w717044 (hN : w815387) (hM : w887255 C f i) : Finite (v617641 f (maximalIdeal A)) ∧ ∃ w456816 : 𝒳 → ℕ,
    (∀ y, 0 < w456816 y ∧ ((f.stalkMap y).hom.FormallySmooth → w456816 y = 1) ∧
      (¬(f.stalkMap y).hom.FormallySmooth → w449344 f (maximalIdeal A) y (w456816 y))) ∧
    ∀ q : v617641 f (maximalIdeal A), ¬(f.stalkMap (v586620 q.1.1)).hom.FormallySmooth ∧ w456816 (v586620 q.1.1) = q.1.2 := by
  obtain ⟨hn, hf⟩ := hN E A C 𝒳 f i hM
  refine ⟨Finite.of_injective _ (sigma_mk_injective (β := fun P : PrimeSpectrum A => v617641 f P.asIdeal)
    (i := ⟨maximalIdeal A, inferInstance⟩)), ?_⟩
  have H : ∀ y, ∃ m, 0 < m ∧ ((f.stalkMap y).hom.FormallySmooth → m = 1) ∧
      (¬(f.stalkMap y).hom.FormallySmooth → w449344 f (maximalIdeal A) y m) := by
    intro y
    by_cases hy : (f.stalkMap y).hom.FormallySmooth
    · exact ⟨1, one_pos, fun _ => rfl, fun h => absurd hy h⟩
    · obtain ⟨m, hm⟩ := (hn y).1.mp hy
      have h0 : (f y).asIdeal ≠ ⊥ := fun h0 => by
        obtain ⟨π, h1, h2, -⟩ := hm
        have h3 : π = 0 := Ideal.mem_bot.mp (h0 ▸ h1)
        exact h2 (h3 ▸ Ideal.zero_mem _)
      have h1 : (f y).asIdeal = maximalIdeal A := eq_maximalIdeal (Ideal.IsPrime.isMaximal (f y).isPrime h0)
      exact ⟨m, ((hn y).2 m hm).1, fun h => absurd h hy, fun _ => h1 ▸ hm⟩
  choose w456816 w125360 using H
  refine ⟨w456816, w125360, fun q => ?_⟩
  have h1 : (f (v586620 q.1.1)).asIdeal = maximalIdeal A := w034630.w012098 q
  have ht : w449344 f (f (v586620 q.1.1)).asIdeal (v586620 q.1.1) q.1.2 := by
    rw [h1]
    exact q.2.2
  have hs := (hn _).1.mpr ⟨_, ht⟩
  refine ⟨hs, ((hn _).2 _ ht).2.1 _ ?_⟩
  rw [h1]
  exact (w125360 _).2.2 hs

theorem v566686 (hP : v819083) (hM : w887255 C f i) (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A)) :
    ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (v586620 p)).hom.FormallySmooth} ↪
      v617641 f (maximalIdeal A), ∀ p, v586620 (e p).1.1 = v586620 p.1 := by
  by_cases h0 : (v586620 o).asIdeal = ⊥
  · obtain ⟨e, -⟩ := hP E A C 𝒳 f i hM k o _ rfl
    have : IsEmpty {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (v586620 p)).hom.FormallySmooth} := ⟨fun p => by
      obtain ⟨π, h1, h2, -⟩ := (e p).2.2
      rw [h0, Ideal.mem_bot] at h1
      exact h2 (h1 ▸ Ideal.zero_mem _)⟩
    exact ⟨Function.Embedding.ofIsEmpty, fun p => this.elim p⟩
  · have h1 : v586620 o = (⟨maximalIdeal A, inferInstance⟩ : PrimeSpectrum A) :=
      PrimeSpectrum.ext (eq_maximalIdeal (Ideal.IsPrime.isMaximal (v586620 o).isPrime h0))
    obtain ⟨e, he⟩ := hP E A C 𝒳 f i hM k o ⟨maximalIdeal A, inferInstance⟩ h1
    exact ⟨e, he⟩

theorem w505798 (hP : v819083) (hM : w887255 C f i) (y : 𝒳) (hy : ¬(f.stalkMap y).hom.FormallySmooth) :
    ∃ q : v617641 f (maximalIdeal A), v586620 q.1.1 = y := by
  let p : Spec (.of (𝒳.residueField y)) ⟶ 𝒳 := 𝒳.fromSpecResidueField y
  have hp : v586620 p = y := Scheme.fromSpecResidueField_apply y _
  obtain ⟨e, he⟩ := v566686 hP hM _ (p ≫ f)
  exact ⟨e ⟨p, rfl, by rwa [hp]⟩, (he _).trans hp⟩

theorem v812981 {β : Type} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] (hP : v819083)
    (hM : w887255 C f i) [Finite (v617641 f (maximalIdeal A))] (G : 𝒳 → β) (G' : v617641 f (maximalIdeal A) → β)
    (h0 : ∀ q, 0 ≤ G' q) (hG : ∀ q : v617641 f (maximalIdeal A), G (v586620 q.1.1) ≤ G' q) (k : Type) [Field k]
    (o : Spec (.of k) ⟶ Spec (.of A)) (T : Finset (Spec (.of k) ⟶ 𝒳))
    (hT : ∀ p ∈ T, p ≫ f = o ∧ ¬(f.stalkMap (v586620 p)).hom.FormallySmooth) : ∑ p ∈ T, G (v586620 p) ≤ ∑ᶠ q, G' q := by
  obtain ⟨e, he⟩ := v566686 hP hM k o
  have := Fintype.ofFinite (v617641 f (maximalIdeal A))
  let j : T ↪ v617641 f (maximalIdeal A) := ⟨fun p => e ⟨p.1, hT p.1 p.2⟩, fun p p' h =>
    Subtype.ext (congrArg (·.1) (e.injective h))⟩
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map j))
    fun q _ _ => h0 q)
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : v586620 (j p).1.1 = v586620 p.1 := he ⟨p.1, hT p.1 p.2⟩
  rw [← h1]
  exact hG _

theorem v017624 {β : Type} [AddCommMonoid β] [Finite (v617641 f (maximalIdeal A))] {w456816 : 𝒳 → ℕ}
    (h : ∀ q : v617641 f (maximalIdeal A), ¬(f.stalkMap (v586620 q.1.1)).hom.FormallySmooth ∧ w456816 (v586620 q.1.1) = q.1.2)
    (G : 𝒳 → β) : ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of A)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ f = o ∧ ¬(f.stalkMap (v586620 p)).hom.FormallySmooth) ∧
        ∑ p ∈ T, G (v586620 p) = ∑ᶠ q : v617641 f (maximalIdeal A), G (v586620 q.1.1) := by
  have := Fintype.ofFinite (v617641 f (maximalIdeal A))
  let j : v617641 f (maximalIdeal A) ↪ (_ ⟶ 𝒳) := ⟨fun q => q.1.1, fun q q' hq => by
    have hq' : q.1.1 = q'.1.1 := hq
    exact Subtype.ext (Prod.ext hq' (by rw [← (h q).2, ← (h q').2, hq']))⟩
  refine ⟨_, inferInstance, Spec.map (CommRingCat.ofHom (algebraMap A _)), Finset.univ.map j, fun p hp => ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q.2.1, (h q).1⟩
  · rw [Finset.sum_map, finsum_eq_sum_of_fintype]
    rfl

end w474720

open w474720 IsLocalRing v861911 in
theorem w474720 : w596663 := by
  intro w537204 hI _ hN hP hC hT hE F _ _ C l
  have : IsDiscreteValuationRing (v349236 l) := (Scheme.w054894 F _ (w034630.v254817 l)).1
  have up : ∀ {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (v349236 l))} {i : C.X ⟶ 𝒳}, w887255 C f i →
      ∃ (ν : ℕ) (_ : IsIntegral 𝒳), w521055 C _ ν f i ∧ (ν : ℕ∞) = ENat.card (v617641 f (maximalIdeal _)) := by
    intro 𝒳 f i hM
    have := (w717044 hN hM).1
    have h := ENat.card_eq_coe_natCard (v617641 f (maximalIdeal _))
    obtain ⟨_, h'⟩ := (hE F C l 𝒳 f i _).mpr ⟨hM, h.le⟩
    exact ⟨_, ‹_›, h', h.symm⟩
  have w456816 : ∀ {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {f : 𝒳 ⟶ Spec (.of (v349236 l))} {i : C.X ⟶ 𝒳}, w887255 C f i →
      ∀ {U θ y m} k, w290935 f U θ → y ∈ U → w449344 f (maximalIdeal _) y m → (w449557 f U θ y k ↔ k ≤ m) :=
    fun hM _ _ _ _ k h1 h2 h3 => hT F _ _ _ _ _ _ _ k (v915263 w537204 hI hM h1) h1 h2 h3
  refine ⟨le_antisymm ?_ ?_, fun hg => ?_, fun m => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · refine le_iInf fun 𝒳 => le_iInf fun f => le_iInf fun i => le_iInf fun hM => ?_
    obtain ⟨ν, _, h1, h2⟩ := up hM
    exact iInf₂_le_of_le ν ⟨𝒳, ‹_›, f, i, h1⟩ h2.le
  · refine le_iInf₂ ?_
    rintro ν ⟨𝒳, _, f, i, h⟩
    obtain ⟨hM, h2⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
    exact iInf_le_of_le 𝒳 (iInf_le_of_le f (iInf₂_le_of_le i hM h2))
  · have h2 : (2 : ℝ) ≤ C.w236986 := by exact_mod_cast hg
    have h0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ w687699 C.w236986 s := fun s hs =>
      le_trans (by rw [w687699, ite_eq_left (by linarith)]; linarith) (w423101 hg hs)
    have down : ∀ s, w111095 C (l.valuation F).valuationSubring s → ∃ (𝒳 : Scheme.{0})
        (f : 𝒳 ⟶ Spec (.of (v349236 l))) (i : C.X ⟶ 𝒳), w887255 C f i ∧
          ∑ᶠ q : v617641 f (maximalIdeal _), (1 / q.1.2 : ℝ) ≤ s := by
      rintro s ⟨ν, 𝒳, _, f, i, m, h, hm, hch, hs⟩
      obtain ⟨hM, -⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
      obtain ⟨_, t, -, ht⟩ := w717044 hN hM
      obtain ⟨k, _, o, T, h3, h4⟩ := v017624 ht fun y => (1 / m y : ℝ)
      refine ⟨𝒳, f, i, hM, le_trans ?_ (h4.symm.trans_le (hs k o T h3))⟩
      have := Fintype.ofFinite (v617641 f (maximalIdeal (v349236 l)))
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      refine Finset.sum_le_sum fun q _ => ?_
      obtain ⟨U, θ, h5, w911673, h7⟩ := hch (v586620 q.1.1)
      exact one_div_le_one_div_of_le (by exact_mod_cast hm _)
        (by exact_mod_cast (w456816 hM _ w911673 h5 q.2.2).mp (h7 _ h5))
    have hs0 : ∀ {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (v349236 l))),
        0 ≤ ∑ᶠ q : v617641 f (maximalIdeal _), (1 / q.1.2 : ℝ) := fun f => finsum_nonneg fun q => by positivity
    refine le_antisymm (csInf_le_csInf ⟨0, ?_⟩ (Set.insert_nonempty _ _) (Set.insert_subset_insert ?_))
      (le_csInf (Set.insert_nonempty _ _) ?_)
    · rintro _ (rfl | ⟨s, hs, rfl⟩)
      · linarith
      · obtain ⟨𝒳, f, i, -, h⟩ := down s hs
        rw [w477239]
        exact h0 s ((hs0 f).trans h)
    · rintro _ ⟨𝒳, f, i, hM, rfl⟩
      obtain ⟨ν, _, h1, -⟩ := up hM
      obtain ⟨_, t, ht, ht'⟩ := w717044 hN hM
      refine ⟨_, ⟨ν, 𝒳, ‹_›, f, i, t, h1, fun y => (ht y).1, fun y => ?_, fun k _ o T h3 => ?_⟩, w477239 _ _⟩
      · obtain ⟨U, θ, h5, w911673⟩ := h1.2.2.2.1 y
        refine ⟨U, θ, h5, w911673, fun z hz => ?_⟩
        by_cases hs : (f.stalkMap z).hom.FormallySmooth
        · exact Or.inl ((ht z).2.1 hs)
        · exact (w456816 hM _ w911673 hz ((ht z).2.2 hs)).mpr le_rfl
      · exact v812981 hP hM (fun y => (1 / t y : ℝ)) _ (fun q => by positivity)
          (fun q => by rw [(ht' q).2]) k o T h3
    · have hb : BddBelow (insert (2 * C.w236986 - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (v349236 l)))
          (i : C.X ⟶ 𝒳), w887255 C f i ∧ r = w687699 C.w236986 (∑ᶠ q : v617641 f (maximalIdeal _), (1 / q.1.2 : ℝ))}) := by
        refine ⟨0, ?_⟩
        rintro _ (rfl | ⟨𝒳, f, i, -, rfl⟩)
        · linarith
        · exact h0 _ (hs0 f)
      rintro _ (rfl | ⟨s, hs, rfl⟩)
      · exact csInf_le hb (Set.mem_insert _ _)
      · obtain ⟨𝒳, f, i, hM, h⟩ := down s hs
        rw [w477239]
        exact csInf_le_of_le hb (Set.mem_insert_of_mem _ ⟨𝒳, f, i, hM, rfl⟩) (w423101 hg h)
  · rintro ⟨ν, 𝒳, _, f, i, U, ω, c, h, ha, H⟩
    obtain ⟨hM, -⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
    obtain ⟨_, t, -, ht⟩ := w717044 hN hM
    refine ⟨𝒳, f, i, (w649625 w537204 hI hC hM fun y => ⟨(H y).1, (H y).2.1⟩).mp ha, fun q => ?_⟩
    obtain ⟨h1, h2, h3⟩ := H (v586620 q.1.1)
    exact (w456816 hM _ h2 h1 q.2.2).mp ((h3 _ h1).2 (ht q).1)
  · rintro ⟨𝒳, f, i, hS, H⟩
    have hM := hS.1
    obtain ⟨ν, _, h1, -⟩ := up hM
    obtain ⟨U, ω, c, hc⟩ := v319415 w537204 hI hC hM
    refine ⟨ν, 𝒳, ‹_›, f, i, U, ω, c, h1, (w649625 w537204 hI hC hM fun y => ⟨(hc y).1, (hc y).2.1⟩).mpr hS,
      fun y => ⟨(hc y).1, (hc y).2.1, fun z hz => ⟨(hc y).2.2 z hz, fun hs => ?_⟩⟩⟩
    obtain ⟨q, rfl⟩ := w505798 hP hM z hs
    exact (w456816 hM _ (hc y).2.1 hz q.2.2).mpr (H q)
  · rintro ⟨ν, 𝒳, _, f, i, m, U, ω, c, h, H, ha, k, _, o, T, h3, h4⟩
    obtain ⟨hM, -⟩ := (hE F C l 𝒳 f i ν).mp ⟨‹_›, h⟩
    have := (w717044 hN hM).1
    refine ⟨𝒳, f, i, (w649625 w537204 hI hC hM fun y => ⟨(H y).1, (H y).2.1⟩).mp ha, h4.trans
      (v812981 hP hM m _ (fun q => Nat.zero_le _) (fun q => ?_) k o T h3)⟩
    obtain ⟨h1, h2, h3, -⟩ := H (v586620 q.1.1)
    exact (w456816 hM _ h2 h1 q.2.2).mp h3
  · rintro ⟨𝒳, f, i, hS, H⟩
    have hM := hS.1
    obtain ⟨ν, _, h1, -⟩ := up hM
    obtain ⟨U, ω, c, hc⟩ := v319415 w537204 hI hC hM
    obtain ⟨_, t, ht, ht'⟩ := w717044 hN hM
    obtain ⟨k, _, o, T, h3, h4⟩ := v017624 ht' t
    refine ⟨ν, 𝒳, ‹_›, f, i, t, U, ω, c, h1, fun y => ⟨(hc y).1, (hc y).2.1, ?_, (hc y).2.2⟩,
      (w649625 w537204 hI hC hM fun y => ⟨(hc y).1, (hc y).2.1⟩).mpr hS, k, ‹_›, o, T, h3, ?_⟩
    · by_cases hs : (f.stalkMap y).hom.FormallySmooth
      · exact Or.inl ((ht y).2.1 hs)
      · exact (w456816 hM _ (hc y).2.1 (hc y).1 ((ht y).2.2 hs)).mpr le_rfl
    · exact H.trans ((finsum_congr fun q => (ht' q).2.symm).trans h4.symm).le

end w439130.w893729.w052580
