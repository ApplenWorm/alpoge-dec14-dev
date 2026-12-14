import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w011270

open w439130.V.w052580

variable {K : Type} [Field K]

theorem w835024 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem w986015 (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem w671458 (w840653 : v342224) (w892929 : w893653) (w648136 : w413583) (w208019 : w507421)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → w539958 p') (w592256 : w502629 ℂ K (p + 1))
    (w463900 : w611105 (v489398 ℂ c y)) (X : v827334 ℂ K) (O : ValuationSubring K)
    (hO : w561641 X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : w101243 D z) (w490566 : ∀ l, z l ∈ O) (w886360 : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    v466245 D c y ∈ O ∧ ∀ l, w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := w840653 ℂ K X O hO
  by_cases w264725 : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT w264725
    have hcons : ∀ r : K, r ∈ O → ∀ a, v015178 D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold v015178
      refine w835024 O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine w886360 k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => w490566 i)⟩
    · unfold v466245; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold w886219; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (w490566 l) a)
  push Not at w264725
  obtain ⟨i, hi⟩ := w264725
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (w490566 i)) hi
  have w793388 : D i (z i) = 1 := by simpa using hD.1 i i
  have w452736 : π ≠ 0 := hπ.1.1
  have w997113 : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have w610826 : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w452736))]
      exact hlt
    have w322930 : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ w452736]
    have w242314 : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (w986015 O w610826 (w886360 i _ w322930))
        (w986015 O hvw (w886360 i _ w997113))
    rw [w793388, map_one] at w242314
    exact lt_irrefl _ w242314
  have hdisc : v454792 O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at w793388, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := w648136 ℂ K p t O D z c y i hD w886360 hdisc (w463900 O hconst)
  have w728137 : ∀ l, w886219 D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => w490566 k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (w886219 D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => w490566 k)
  refine ⟨?_, w728137⟩
  obtain _ | p' := p
  · rw [← w892929 ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => w886360 l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact w208019 K X p' t O D z c y i (hclosed p' rfl) w592256 hO hD w490566 w886360 hdisc.1 w463900

end w011270

theorem w011270 : w959243 := by
  intro w817078 w840653 w845615 w241891 w892929 w648136 w208019 K _ _ p t c y hclosed w245098 w592256 w463900
  classical
  obtain ⟨X, hX, hXm⟩ := w817078 ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun w465623 : Fin t × Fin p => y w465623.1 w465623.2) w245098 w592256
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, w441784, hT⟩ := hXm b q hq
  obtain ⟨D, hD, w238492⟩ := (w241891 ℂ K (p + 1) z).2 X b q w592256 w441784
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.w667821 b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.w461946 b r →
      v466245 D c y ∈ O ∧ ∀ l, w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr w555954
    have hsub : X.w461946 b q ⊆ O := by rw [w555954]; exact w727194 hr
    refine w011270.w671458 w840653 w892929 w648136 w208019 c y hclosed w592256 w463900 X O
      ⟨hO, b, r, w555954⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [w555954] at hw'
      have h2 := w238492 r hr a w hw'
      rw [← w555954] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, w238492 q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact w845615 ℂ K X (p + 1) b q _ w592256 hX fun O r hO hr w555954 => (key O r hO hr w555954).1
  · exact w845615 ℂ K X (p + 1) b q _ w592256 hX fun O r hO hr w555954 => (key O r hO hr w555954).2 l

end w439130.w691679
