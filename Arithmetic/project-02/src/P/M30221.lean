import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w102563

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w736738 (X : v827334 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b)) {y : K}
    (hy : y ∈ X.w667821 b) : y ∈ X.w461946 b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem w402434 {X Y Z : v827334 L K} (h1 : v607959 X Y) (h2 : v607959 Y Z) : v607959 X Z := by
  intro b
  obtain ⟨w747348, hb1⟩ := h1 b
  obtain ⟨w277002, w055743⟩ := h2 w747348
  exact ⟨w277002, w055743.trans hb1⟩

def w406164 (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, w285409⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy w285409
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, w285409⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 w285409)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def tov129527 (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem v093008 (O : ValuationSubring K) {z : K} (w333658 : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ w333658])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem w660849 (hC : w615998) (X X' : v827334 L K) (w477127 : v607959 X' X) (O : ValuationSubring K)
    (hO : w561641 X O) : w561641 X' O := by
  obtain ⟨w713276, b, q, w385587⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.w461946 b q := fun y => by
    rw [← SetLike.mem_coe, w385587]
  have w003287 : ∀ y ∈ X.w667821 b, y ∈ O := fun y hy => (hmem y).2 (w736738 X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => w003287 _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.w667821 b', y ∈ O := fun y hy => hq' (w736738 X' b' q' hy)
  obtain ⟨w277002, w055743⟩ := w477127 b'
  let P : PrimeSpectrum (X'.w667821 b') :=
    ⟨Ideal.comap (tov129527 _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.w667821 b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (tov129527 _ O hA a)
  have w403388 : ∀ a : X'.w667821 b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (tov129527 _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := w406164 (X'.w667821 b') P.asIdeal
  have hSA : ∀ y ∈ X'.w667821 b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have w729437 : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, w722735⟩ hy
    refine ⟨⟨_, w722735⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, w403388 t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have w755456 : X.w667821 b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x w277002 ∈ X'.w667821 b' := w055743 (Algebra.subset_adjoin ⟨i, rfl⟩)
    have w917417 : X.x b / X.x w277002 ∈ X'.w667821 b' := w055743 (Algebra.subset_adjoin ⟨b, rfl⟩)
    have w573381 : O.valuation (X.x b / X.x w277002) = 1 := by
      refine v093008 O (div_ne_zero (hx0 b) (hx0 w277002)) (hA _ w917417) ?_
      rw [inv_div]
      exact w003287 _ (Algebra.subset_adjoin ⟨w277002, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x w277002 * (X.x b / X.x w277002)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x w277002) (X.x b), mul_div_mul_right _ _ (hx0 w277002)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (w729437 _ (hSA _ w917417) w573381)
  refine ⟨w713276, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have w560686 : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.w667821 b).one_mem⟩
    have w401429 : O.valuation (s : K) = 1 := v093008 O hs0 (w003287 _ s.2) w560686
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (w755456 hsy) (w729437 _ (w755456 s.2) w401429)
  · rintro ⟨s, hs, hsy⟩
    have w401429 := w403388 s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at w401429
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, w401429, inv_one]

theorem w424344 {E : Type} [Field E] [Algebra L E] (Y : v827334 L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : w898903 Y μ' p) :
    w898903 Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem v307693 (X : v827334 L K) (Δ : w546665 X) (O : ValuationSubring K) :
    1 ≤ v700469 Δ O := by
  unfold v700469
  exact le_sup_left

theorem w737274 (X X' : v827334 L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, w561641 X O → w561641 X' O) (D : ValuationSubring E) :
    w260606 X' μ' E D ≤ w260606 X μ E D := by
  unfold w260606
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem v305056 {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (w446516 : ∀ i j, r i j ∨ r j i) (w208364 : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (w446516 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact w208364 _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end w102563

open w102563 in
theorem w102563 : w504711 := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨w515559, p, hp, w592256, w264725⟩ := hE
  refine ⟨w515559, p, hp, w592256, fun Y hY => ?_⟩
  obtain ⟨Y', w503456, hY'⟩ := hR L K X (Finset.univ.image
    fun w842588 : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x w842588.1 : K) / (Y.x w842588.2 : K))
  obtain ⟨X', w092400, w962782⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have w536100 : w099957 X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := w962782 b
    obtain ⟨c, hc⟩ := v305056 (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.w667821 b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.w667821 b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.w667821 b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => w736738 X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, w561641 X O → w561641 X' O := fun O hO =>
    w660849 hC X X' (w402434 w962782 w503456) O hO
  exact w424344 Y (fun D => w737274 X X' E _ _ (fun O => v307693 X _ O) hX D)
    (w264725 X' Y w092400 hY w536100)

end w439130.w633140
