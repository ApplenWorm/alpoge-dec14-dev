import P.M36082
import P.M16935
import P.M09898
import P.M73914
import P.M26874
import P.M79718

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module w439130.w733592.w726078

namespace w439130.w733592.w206183

def w150447 {k K : Type} {p M c s : ℕ} : v692232 k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem w481960 {K F : Type} [Field K] [Field F] (z : v294081 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have w918091 : z.val 0 = 0 := by rw [w557432 z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [w918091, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem w614082 {K F : Type} [Field K] [Field F] (z : v294081 K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (w481960 z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem w042481 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem w708243 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (w042481 w S₁ g)) (w042481 w _ g)

end w439130.w733592.w206183

namespace w439130.w733592

open w206183

theorem w812167 : w483625 := by
  intro compactness w572097 w120204 k K _ _ _ _ Y Δ p m τ f w423081
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, w544230⟩ := w120204 k K Y Δ p m τ f w423081
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have w632393 := w626513 Δ D (E : Set K) m f w544230
  obtain ⟨s, hs⟩ := compactness K (w838412 Δ (p := p)) (w489452 Δ D E m f) (w637107 Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := w632393 O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, w512740, w407711, -⟩ := w544230 ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ w637107 Δ D E c, O.valuation b < 1) → v225906 Δ D E c := by
    intro O c hB
    by_contra w573381
    have := hB 1 (by simp [w637107, w573381])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (v225906 Δ D E)).biUnion fun c => (v761929 Δ c).toFinset) with w119769
  have hU : ∀ u ∈ U, v882934 D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [w119769, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨w407711, w512740⟩
    · exact w270586 Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have w775804 : ∀ c ∈ s, ∀ u, v225906 Δ D E c → v761929 Δ c = some u → u ∈ U := fun c hc u w573381 hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, w573381⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set w916375 : Fin U.card → Fin p → K := fun β => (e.symm β).1 with w546827
  have w391890 : ∀ β, v882934 D (w916375 β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have w817826 : ∀ β i, w916375 β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have w355773 : ∀ β i, w916375 β i ≠ 0 := by
    intro β i h0
    apply w391890 β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have w931672 : ∀ β, v882934 D (w916375 β) ∈ E := fun β => w585177 τ f D hD halg (w916375 β) (w817826 β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / v882934 D (w916375 β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have w573381 := hvalid O c hB
    have hsome := w015801 Δ D (E : Set K) hk w573381 hB
    have hu : v761929 Δ c = some ((v761929 Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, w775804 c hc _ w573381 hu⟩, ?_⟩
    simp only [w546827, Equiv.symm_apply_apply]
    exact w819307 Δ D (E : Set K) m f w573381 hu hA hB i
  choose Sc w229605 w382967 w406952 w617385 using fun i => w437497 (k := k) (fun β => v882934 D (w916375 β) ^ m) (f i)
    (fun β => pow_ne_zero _ (w391890 β)) (hdom i)
  set w283887 : Finset k := (s.filter (v225906 Δ D E)).biUnion w150447
  have hconst : ∀ a ∈ w283887, ∃ c ∈ s, v225906 Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [w150447, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [w150447] at ha
  have w011290 : ∀ a ∈ w283887, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, w573381, rfl⟩ := hconst a ha
    exact w573381
  set S : Finset k := w283887 ∪ w283887.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have w305503 : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have w234599 : ∀ a ∈ w283887, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have w338353 : ∀ a ∈ w283887, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {v882934 D (w916375 β), (v882934 D (w916375 β))⁻¹} ∪ Finset.univ.image (w916375 β) ∪
      Finset.univ.image (fun i => (w916375 β i)⁻¹)) ∪ S.image (algebraMap k K) with w149303
  set G : Finset K := s.biUnion fun c => w489452 Δ D E m f c ∪ w637107 Δ D E c
  set w427199 : ℕ := ∏ i, w229605 i
  have w823918 : (1 : ℝ) ≤ w427199 := by
    have : 1 ≤ w427199 := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => w406952 i
    exact_mod_cast this
  have w183287 : ∀ i, (w229605 i : ℝ) ≤ w427199 := by
    intro i
    have : w229605 i ∣ w427199 := Finset.dvd_prod_of_mem w229605 (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := w823918; exact_mod_cast (zero_lt_one.trans_le this)) this
  set w862183 : ℕ := ∑ i, w382967 i
  have w379958 : ∀ i, w382967 i ≤ w862183 := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have w262360 : 0 ≤ Real.log w427199 := Real.log_nonneg w823918
  refine ⟨D, U.card, w916375, G, G₀, S, Real.log w427199 + w862183 + m, hD, fun β => ⟨w391890 β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [w149303, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact w931672 β
    · exact inv_mem (w931672 β)
    · exact w817826 β i
    · exact inv_mem (w817826 β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T w554030 hG₀ w926297
  have w187845 : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have w142726 : ∀ β, ∀ a ∈ ({v882934 D (w916375 β), (v882934 D (w916375 β))⁻¹} ∪ Finset.univ.image (w916375 β) ∪
      Finset.univ.image (fun i => (w916375 β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have w359042 : ∀ β, v882934 D (w916375 β) ∈ z.A := fun β => w142726 β _ (by simp)
  have w759308 : ∀ β, (v882934 D (w916375 β))⁻¹ ∈ z.A := fun β => w142726 β _ (by simp)
  have mu : ∀ β i, w916375 β i ∈ z.A := fun β i => w142726 β _ (by simp)
  have mu' : ∀ β i, (w916375 β i)⁻¹ ∈ z.A := fun β i => w142726 β _ (by simp)
  have w542968 : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ w489452 Δ D E m f c ∪ w637107 Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have w029106 : f 0 ≠ 0 := by
    intro h0
    apply w423081.2.1.1
    simp [v440608, h0]
  set J : Fin U.card → F := fun β => z.val (v882934 D (w916375 β)) with w094489
  set w434347 : Fin U.card → Fin p → F := fun β i => z.val (w916375 β i) with w685003
  have w173942 : ∀ β, J β ≠ 0 := fun β => v422543 z (w359042 β) (w759308 β) (w391890 β)
  have hUne : ∀ β i, w434347 β i ≠ 0 := fun β i => v422543 z (mu β i) (mu' β i) (w355773 β i)
  have w124974 : z.val (f 0) ≠ 0 := v422543 z (w187845 0) (mf' 0) w029106
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose w443624 hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose w309906 w455965 using fun w : FinitePlace F => w572097 K F z w.1 (hna w)
  choose w364621 w730265 w699865 w395233 using fun w => hs (w309906 w)
  have w193982 : ∀ w, v225906 Δ D E (w364621 w) := fun w => hvalid _ _ (w395233 w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ w283887, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (v761929 Δ (w364621 w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := w809619 Δ (Option.not_isSome_iff_eq_none.1 hn)
    have w573381 := w193982 w
    have hmem : a ∈ w283887 := Finset.mem_biUnion.2 ⟨w364621 w, Finset.mem_filter.2 ⟨w730265 w, w573381⟩, by
      rw [ha]; simp [w150447]⟩
    rw [ha] at w573381
    have hB : algebraMap k K a ∈ w637107 Δ D E (w364621 w) := by
      rw [ha]; simp [w637107, w573381, w106818]
    have h1 := (w455965 w _ (w542968 a (w234599 a hmem))).2.1 (w395233 w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set w452174 : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(v761929 Δ (w364621 w)).get (hsome w hg), w775804 _ (w730265 w) _ (w193982 w) (Option.some_get _).symm⟩ else w443624 w
    with w811607
  set w292459 : FinitePlace F → ℝ := fun w => Real.log (w (J (w452174 w))) -
    if ∃ i, w (w434347 (w452174 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with w385902
  have w286934 : w292459.support.Finite := by
    convert w299196 J w434347 w173942 hUne w452174
  have w931146 : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have w404670 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ w283887, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, w713276⟩ := this
      rcases w713276.lt_or_gt with hlt | hgt
      · have hA := w542968 a (w234599 a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact w542968 _ (w338353 a ha)
        have w183632 : z.val (algebraMap k K a) ≠ 0 :=
          v422543 z hA hA' ((map_ne_zero (algebraMap k K)).2 (w011290 a ha))
        have w602823 : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, v122144 z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 w183632) |>.2 hlt
        have h1 := w678115 w w602823
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (w338353 a ha)
        linarith
      · have h1 := w678115 w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (w234599 a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := w678115 w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * w292459 w +
      (w862183 + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have w404670 : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have w132949 : (0 : ℝ) ≤ w862183 + m := by positivity
    by_cases hg : good w
    · set u := (v761929 Δ (w364621 w)).get (hsome w hg) with w657862
      have hu : v761929 Δ (w364621 w) = some u := (Option.some_get _).symm
      have w577920 : w916375 (w452174 w) = u := by simp [w811607, hg, w546827, w657862]
      have hA : ∀ a ∈ w489452 Δ D E m f (w364621 w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        w481960 z (w309906 w) w.1 (w455965 w) (w554030 a (mG _ (w730265 w) a (Finset.mem_union_left _ ha))) (w699865 w a ha)
      have hB : ∀ b ∈ w637107 Δ D E (w364621 w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        w614082 z (w309906 w) w.1 (w455965 w) (w554030 b (mG _ (w730265 w) b (Finset.mem_union_right _ hb))) (w395233 w b hb)
      have key := w157998 Δ D (E : Set K) m f z w (w364621 w) u (w193982 w) hu hA hB w187845 w124974 (w577920 ▸ w359042 (w452174 w))
        (w577920 ▸ w759308 (w452174 w)) (fun i => w577920 ▸ ⟨mu (w452174 w) i, mu' (w452174 w) i⟩) (w926297 w hg.1)
      have hT : w292459 w = Real.log (w (z.val (v882934 D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [w385902, w094489, w685003, w577920]
      rw [hT]
      nlinarith
    · have w577920 : w452174 w = w443624 w := by simp [w811607, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := w042481 w.1 S _
      have w632629 : 0 < w (J (w443624 w)) := FinitePlace.pos_iff.2 (w173942 _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ w862183 * w (J (w443624 w)) ^ m := by
        intro i
        have h := (w617385 i F z (w187845 i) (mf' i) (fun β => pow_mem (w359042 β) m) (fun a ha => w542968 a (w305503 i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (v882934 D (w916375 β) ^ m))) ≤ w (J (w443624 w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [v855644 z (w359042 β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ w382967 i ≤ P ^ w862183 :=
          (pow_le_pow_left₀ (zero_le_one.trans (w042481 w.1 _ _)) (w708243 w.1 _ (w305503 i))
            _).trans (pow_le_pow_right₀ hP1 (w379958 i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := w569699 w.1 (fun i => z.val (f i)) w124974 one_pos (by positivity) w632629 m hb
      have w011886 : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        w452971 w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, w011886] at key
      have hT : Real.log (w (J (w443624 w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ w292459 w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (v142292 w)).le
        simp only [w385902, w577920]
        split_ifs <;> linarith
      have hN := w931146 w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have w415429 : Real.log (⨆ i, w (z.val (f i))) ≤
          w862183 * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (w443624 w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have w694113 := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log w427199 +
      w862183 * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := w042481 v.1 S _
    have w632629 : 0 < v (J (aI v)) := v.pos_iff.2 (w173942 _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (w427199 * P ^ w862183) * v (J (aI v)) ^ m := by
      intro i
      have h := (w617385 i F z (w187845 i) (mf' i) (fun β => pow_mem (w359042 β) m) (fun a ha => w542968 a (w305503 i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (v882934 D (w916375 β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [v855644 z (w359042 β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ w382967 i ≤ P ^ w862183 :=
        (pow_le_pow_left₀ (zero_le_one.trans (w042481 v.1 _ _)) (w708243 v.1 _ (w305503 i))
          _).trans (pow_le_pow_right₀ hP1 (w379958 i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (w183287 i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := w569699 v.1 (fun i => z.val (f i)) w124974 one_pos (by positivity) w632629 m hb
    have w011886 : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      w452971 v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, w011886] at key
    exact key
  have w471838 := w492435 (fun i => z.val (f i)) w124974 (fun v => Real.log (v (J (aI v)))) w292459 w286934 S
    (fun a => z.val (algebraMap k K a)) T (Real.log w427199) w862183 m w262360 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, w452174, w471838.trans_eq ?_⟩
  simp only [w449595, w385902, w094489, w685003]

end w439130.w733592
