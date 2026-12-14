import Mathlib
import P.M34023
import P.M49724
import P.M71663
import P.M54936
import P.M83854
import P.M11879
import P.M27335
import P.M67513
import P.M04783

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.C

open w099071 w211692 w160848 MvPolynomial
open w598703 (w627172)

noncomputable section

theorem w903752 (S : Finset ℂ) : ∃ w450000 : IntermediateField ℚ ℂ, Countable w450000 ∧
    (∀ z : ℂ, IsAlgebraic w450000 z → z ∈ w450000) ∧ ∀ c ∈ S, c ∈ w450000 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem w374978 {w450000 : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic w450000 z → z ∈ w450000) :
    algebraicClosure ℚ ℂ ≤ w450000 := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem w928399 {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : w350593 Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, w034514, w477261⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(w034514 hb).1, (w034514 hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, w477261]

theorem w093882 {n : ℕ} {w450000 : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ w450000) : g ∈ Set.range (MvPolynomial.map (algebraMap w450000 ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem w926771 {n : ℕ} {w450000 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) w450000) :
    (MvPolynomial.map (algebraMap w450000 ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap w450000 ℂ))]

theorem w739489 {n : ℕ} {w450000 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) w450000) :
    (MvPolynomial.map (algebraMap w450000 ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap w450000 ℂ))

theorem w813315 {n : ℕ} {w450000 : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent w450000 (fun i : S => ξ i)) : S.card ≤ w627172 w450000 ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ w211692.v857391 w450000 (Set.range ξ) := by
    unfold w211692.v857391
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid w450000 ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← w598703.w645496.w447801] at h1
  exact_mod_cast h1

theorem w532189 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem w203229 {w450000 : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin w450000 A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin w450000 B) b) :
    IsAlgebraic (IntermediateField.adjoin w450000 B) a := by
  rw [← w211692.S.w156001.v816072] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid w450000 ℂ).closure B := fun b hb =>
    (w211692.S.w156001.v816072 B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid w450000 ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem w336459 {n : ℕ} {w450000 : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : w627172 w450000 x = 0) (i : Fin n) :
    IsAlgebraic w450000 (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent w450000 (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental w450000 (x i) from hi)
  have h2 := w813315 h1
  simp [h] at h2

theorem w464538 {n : ℕ} {w450000 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ w450000) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : w528275 N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin w450000 (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := w211692.Z.w197219.w942928 N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin w340002 {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin w450000 (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin w340002 {x a} →+* IntermediateField.adjoin w450000 (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact w532189 φ (fun _ => rfl) h1

theorem w212690 {n : ℕ} (w450000 : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin w450000 (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent w450000 (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin w450000 (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = w627172 w450000 x := by
  classical
  obtain ⟨I', w288478, w431691, w119640⟩ := w598703.w645496.w734566 w450000 ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have w579025 : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have w438771 : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := w431691.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [w579025]
    refine w203229 (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact w119640 ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, w288478]
    apply le_antisymm
    · exact w810099.w247991.w739447 _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin w450000 (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact w810099.w247991.w739447 _ _ fun i => by rw [← w438771]; exact h i

theorem w269250 {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ w528275 N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, w528275 N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ w528275 N (ξ i) (ξ a))
  have w416294 : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, w696182⟩ := Finset.exists_max_image U Finset.card ⟨∅, w416294⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨w159584, w955367⟩ := hSU
  refine ⟨S, ?_, w955367, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi w028466
    have := w159584 hi
    simp at this
    exact this w028466
  · intro i w028466 hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using w028466) w159584, ?_⟩
      intro u hu v w573381 huv N hN
      rw [Finset.mem_insert] at hu w573381
      rcases hu with rfl | hu <;> rcases w573381 with rfl | w573381
      · exact huv rfl
      · exact hno v w573381 N (w099071.J.w744148 N _ _ hN)
      · exact hno u hu N hN
      · exact w955367 u hu v w573381 huv N hN
    have := w696182 _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem w296786 {n : ℕ} (w450000 : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ w687955 (Ideal.map (MvPolynomial.map (algebraMap w450000 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) w450000 →ₐ[w450000] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap w450000 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) w450000 →ₐ[w450000] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem w675065 (hB : w424432) (w067157 : w166946) (w860795 : w364640) : w296383 := by
  intro n δ p q hδ w469651 w808703
  classical
  obtain ⟨hq, hpq, w159613⟩ := w808703
  obtain ⟨w648733, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, w216347⟩ := w928399 w469651
  let w220534 : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ w687955 q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ w687955 q, y i = c) → ∀ y ∈ w687955 q, y i = w220534 i := by
    intro i h y hy
    simp only [w220534, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨w450000, w401348, w606061, w209474⟩ := w903752
    (w648733.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image w220534)
  have hQb : algebraicClosure ℚ ℂ ≤ w450000 := w374978 w606061
  have w928914 : ∀ g ∈ w648733, g ∈ Set.range (MvPolynomial.map (algebraMap w450000 ℂ)) := fun g hg =>
    w093882 fun c hc => w209474 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := w211692.Z.w100673.v950857 w211692.Z.w197219.w891605
    w211692.Z.w197219.w479984 w450000 w401348 q hq w648733 hgs w928914
  have w255491 : Ideal.map (MvPolynomial.map (algebraMap w450000 ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) w450000 →ₐ[w450000] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨w586492, rfl⟩ := w928914 g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have w980150 : w455328 q = w627172 w450000 x := by
    have h := (hB n w450000 w606061 x).2
    rwa [w255491] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic w450000 (x i)
  have w846661 : ∀ i, i ∈ J ↔ IsAlgebraic w450000 (x i) := fun i => by simp [J]
  have w745081 : ∀ i, i ∈ J → ∃ c : w450000, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, w606061 _ ((w846661 i).mp hi)⟩, rfl⟩
  have w380577 : ∀ i ∈ J, ∀ y ∈ w687955 q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := w745081 i hi
    have h1 : MvPolynomial.map (algebraMap w450000 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have w108903 : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ w687955 q, y i = c := by
    intro i hi h
    apply hi
    rw [w846661, hcst i h x hxq]
    have h2 : w220534 i ∈ w450000 := w209474 _ (by simp)
    exact isAlgebraic_algebraMap (R := w450000) (A := ℂ) ⟨w220534 i, h2⟩
  have w281603 : {r : ℕ | w619699 (w687955 q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => w211692.Z.w798481.w660418 _⟩⟩
  obtain ⟨T1, w070245, w857782⟩ := Nat.sInf_mem w281603
  have w039105 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, w528275 N (x i) (x a) := by
    intro i hi
    rcases w857782 i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (w108903 i hi)
    · exact ⟨a, ha, N, w099071.J.w744148 N _ _ (hN x hxq)⟩
  have w401203 : ∀ i, IsAlgebraic (IntermediateField.adjoin w450000 (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((w846661 i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := w039105 i hi
      exact w464538 hQb ha (w099071.J.w744148 N _ _ hN)
  obtain ⟨I, w153368, w220392, w420366, w317442⟩ := w212690 w450000 x T1 w401203
  by_cases w579870 : w455328 q = 0
  · have w264725 : ∀ i, i ∈ J := fun i => (w846661 i).mpr (w336459 (w980150 ▸ w579870) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [w579870] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := w745081 i (w264725 i)
      have h1 : MvPolynomial.map (algebraMap w450000 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap w450000 ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [w926771]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [w739489]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) w450000).vars ∪ (C c : MvPolynomial (Fin n) w450000).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨w223984, hy1, y2, hy2, w713276⟩ -
      exact absurd ((w380577 i (w264725 i) w223984 hy1).trans (w380577 i (w264725 i) y2 hy2).symm) w713276
  have w214098 : I.Nonempty := by
    rw [← Finset.card_pos, w317442, ← w980150]
    exact Nat.pos_of_ne_zero w579870
  have hpos : v010796 w450000 x J T1 I :=
    { w361913 := w401348, w477336 := hQb, mem := w846661, sub := w153368, ne := w214098, ind := w220392, alg := w420366, w562150 := w039105 }
  obtain ⟨ξ, hD, w378092, w005232⟩ := w067157 n δ w450000 w450000 x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, w308868⟩ := hB n w450000 w606061 ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap w450000 ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) w450000 →ₐ[w450000] ℂ)) with w880091
  have w477796 : ξ ∈ w687955 Q := w296786 w450000 ξ
  have w224487 : ∀ F : MvPolynomial (Fin n) w450000, aeval ξ F = 0 → MvPolynomial.map (algebraMap w450000 ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [w880091, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine w216347.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have w051119 : b ∈ Set.range (MvPolynomial.map (algebraMap w450000 ℂ)) := w093882 fun c hc => w209474 c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨w277002, rfl⟩ := w051119
    apply w224487
    refine hD.2.1 w277002 ?_ ?_
    · rw [← w926771]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have w237270 : ∀ F : MvPolynomial (Fin n) w340002, aeval ξ F = 0 → MvPolynomial.map (algebraMap w340002 ℂ) F ∈ Q := by
    intro F hF
    have h1 := w224487 (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* w450000) F)
      (by rw [w211692.Z.w100673.w218385 hQb]; exact hF)
    rwa [w211692.Z.w100673.w326542] at h1
  have w207681 : ∀ i ∈ J, ∀ y ∈ w687955 Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := w745081 i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) w450000) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (w224487 _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, w159584, w955367, w696182⟩ := w269250 ξ J
  have w823039 : w619699 (w687955 Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => w207681 i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => w211692.Z.w798481.w660418 _⟩
      · obtain ⟨s, hs, N, hN⟩ := w696182 i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => w211692.Z.w100673.w728827 Q ξ w237270 N s i hN y hy⟩
  have w754823 := w005232 S w159584 w955367
  have hgd : w059199 Q ≤ w059199 q := by
    have h1 : sInf {r : ℕ | w619699 (w687955 Q) r} ≤ S.card := Nat.sInf_le w823039
    unfold w059199
    rw [w308868, w980150, ← w317442]
    omega
  have w931161 : Q = q := by
    by_contra w713276
    have h1 := w159613 Q hQp hpQ (lt_of_le_of_ne hQq w713276)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have w049608 : w455328 q = w627172 w450000 ξ := w931161 ▸ w308868
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with w105903 | ⟨G, w736210, w944467, w402423, w137131⟩
    · have h1 := w813315 w105903
      omega
    · refine ⟨MvPolynomial.map (algebraMap w450000 ℂ) G, w931161 ▸ w224487 G w137131, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => w736210 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap w450000 ℂ))
          (h0.trans (map_zero _).symm))
      · rw [w926771]
        exact w944467
      · rw [w739489]
        intro i hi
        exact w402423 i hi
  · rintro i k N ⟨w223984, hy1, y2, hy2, w713276⟩ hN
    have w028466 : i ∉ J := fun hi => w713276 ((w380577 i hi w223984 hy1).trans (w380577 i hi y2 hy2).symm)
    have w219096 : ξ ∈ w687955 q := w931161 ▸ w477796
    exact w378092 i k N w028466 (hN ξ w219096)

end

end w510821.C
