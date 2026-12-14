import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w917521
open AlgebraicGeometry CategoryTheory

theorem v150396 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : w862952 β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem v918222 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : w862952 β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (v918222 hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem w963184 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (w594299 zy : Fin n → L)
    (hx : ∀ l, v230335 p (x l) (w594299 l)) (hy : ∀ l, v230335 p (y l) (zy l)) :
    v230335 p (∑ l, x l * y l) (∑ l, w594299 l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end w917521

open AlgebraicGeometry CategoryTheory w917521

theorem w917521 : w132632 := by
  intro _ w328260 w914813 w403774 _ w313416 w799479 Φ ι κ _ _ W V U S S' w649013 w950720 w603770 w141772
  have w554030 : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, w818004 (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), w714790 Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := w799479 Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (w141772 i j).1
        (w603770 i).2.1 h.2 ((w141772 i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using w554030
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (w141772 i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, w818004 (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, w818004 (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((w328260 Φ.X).2.2 _ h _ z ((w603770 i).1 hz)).1
  obtain ⟨w787526, w599495⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨w966260, hN1⟩ := w313416 Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) w649013 fun i =>
    ⟨(w603770 i).2.2.1.union (hG i).1, fun f hf => hf.elim ((w603770 i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := w313416 Φ.X (Φ.π ≫ Φ.b) κ U A w950720 hA
  refine ⟨w966260 * N2 * (2 * (w966260 * N2 * (w966260 * N2))) ^ w787526, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have w560823 : w966260 ∣ w966260 * N2 * (2 * (w966260 * N2 * (w966260 * N2))) ^ w787526 :=
    (dvd_mul_right w966260 N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, w573381⟩ := hpS f (Or.inl hf)
    exact ⟨z, v150396 hβ w560823 hz, w573381⟩
  obtain ⟨j, w226671, w004919⟩ := hN2 L q β' hβ'
  have hpV : v586620 p ∈ Φ.π ⁻¹ᵁ V i := (w603770 i).1 hpi
  have hqV : v586620 q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : v586620 (q ≫ Φ.π) = v586620 (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : v586620 (q ≫ Φ.π) = Φ.π (v586620 q) := rfl
    have w694113 : v586620 (spec σ ≫ p ≫ Φ.π) = Φ.π (v586620 (spec σ ≫ p)) := rfl
    have w033666 : v586620 (spec σ ≫ p) = v586620 p := ((w914813 Φ.X E p).2.2 L σ).1
    show Φ.π (v586620 q) ∈ V i
    rw [← e2, e1, w694113, w033666]
    exact hpV
  refine ⟨j, w226671, fun f hf => ?_⟩
  have w162464 : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨v586620 q, trivial, w226671, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f w162464
  have ha : ∀ l, ∃ z ∈ β' N2, v230335 q (coef i j f l) z := fun l =>
    w004919 _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, w162464, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' w966260, v230335 q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, w573381⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, w162464, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps w966260 hz, ?_⟩
    rw [← hh] at w573381 ⊢
    have s1 := ((w914813 Φ.X E p).2.1 _ h _ z hpV).1 w573381
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((w403774 Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have w624511 := (((w403774 Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at w624511
    have w886459 := (((w403774 Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 w624511
    rw [← Scheme.Hom.app_eq_appLE] at w886459
    exact ((w914813 Φ.X L q).2.1 _ h _ _ hqV).2 w886459
  choose w276667 hza hva using ha
  choose w683415 w931373 w173606 using hg
  have w573381 := w963184 q _ _ _ _ hva w173606
  rw [← hfeq] at w573381
  refine ⟨∑ l, w276667 l * w683415 l, ?_, w573381⟩
  have hlen : len i j f ≤ w787526 :=
    w599495 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, w162464, rfl⟩⟩⟩)
  refine v150396 hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (v918222 hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact v150396 hβ' (dvd_mul_left N2 w966260) (hza l)
  · exact v150396 hβ' (dvd_mul_right w966260 N2) (w931373 l)

end w439130.w285463.v861911
