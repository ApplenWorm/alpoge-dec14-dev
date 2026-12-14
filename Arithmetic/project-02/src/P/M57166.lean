import P.M88846
import Mathlib.Analysis.Complex.Cardinality
noncomputable section
namespace w439130.w618655
namespace w415147
open MvPolynomial V.w052580 w824234

theorem w748205 {R : Type} [CommRing R] (v : ℕ → R) (c : v107705) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← w820787 (aeval (R := ℤ) v)]; simp only [aeval_X]

theorem w542386 (r : MvPolynomial ℕ ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∃ R : MvPolynomial ℕ ℤ,
    ∀ v : ℕ → ℂ, (n : ℂ) * aeval v r = aeval v R := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, fun v => ?_⟩
    have e : (a : ℂ) = a.num / a.den := Rat.cast_def a
    have hd : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    simp only [aeval_C, map_intCast, eq_intCast]
    rw [show algebraMap ℚ ℂ a = (a : ℂ) from rfl, e]
    field_simp
  | add p q hp hq =>
    obtain ⟨n₁, h₁, R₁, e₁⟩ := hp
    obtain ⟨n₂, h₂, R₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, mul_ne_zero h₁ h₂, (n₂ : MvPolynomial ℕ ℤ) * R₁ + (n₁ : MvPolynomial ℕ ℤ) * R₂, fun v => ?_⟩
    simp only [map_add, map_mul, map_natCast, ← e₁ v, ← e₂ v]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, h, R, e⟩ := hp
    exact ⟨n, h, R * X i, fun v => by simp only [map_mul, aeval_X, ← e v]; ring⟩

theorem w348245 (x : ℕ → ℂ) (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ P Q : MvPolynomial ℕ ℤ, aeval x Q ≠ 0 ∧ z * aeval x Q = aeval x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨n, hn, R, w316332⟩ := w542386 r
  obtain ⟨m, hm, S, w459056⟩ := w542386 s
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨(m : MvPolynomial ℕ ℤ) * R, (n : MvPolynomial ℕ ℤ) * S, ?_, ?_⟩
  · simp only [map_mul, map_natCast, ← w459056]
    exact mul_ne_zero hn' (mul_ne_zero hm' hs)
  · simp only [map_mul, map_natCast, ← w316332, ← w459056]
    field_simp

theorem w816503 (x : ℕ → ℂ) (l : List ℂ) (hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ D : MvPolynomial ℕ ℤ, aeval x D ≠ 0 ∧ ∀ z ∈ l, ∃ P : MvPolynomial ℕ ℤ, z * aeval x D = aeval x P := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons z l ih =>
    obtain ⟨D, hD, hP⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨P, Q, hQ, e⟩ := w348245 x z (hl z (by simp))
    refine ⟨Q * D, by simp [hQ, hD], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨P * D, by simp only [map_mul]; rw [← mul_assoc, e]⟩
    · obtain ⟨P', e'⟩ := hP w hw
      exact ⟨Q * P', by simp only [map_mul]; rw [mul_left_comm, e']⟩

theorem w997874 (hc : w173926) (x : ℕ → ℂ) (t : ℂ) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
      ∃ p : v107705, p.val (v189870 t x) = 0 ∧ ∃ t', p.val (v189870 t' x) ≠ 0 := by
  constructor
  · rintro ⟨g, hg, hgt⟩
    obtain ⟨D, hD, hP⟩ := w816503 x ((List.range (g.natDegree + 1)).map fun k => (g.coeff k : ℂ))
      fun z hz => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
        exact (g.coeff k).2
    have hP' : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (g.coeff k : ℂ) * aeval x D = aeval x P := by
      intro k
      by_cases hk : k < g.natDegree + 1
      · exact hP _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    choose P hP using hP'
    let G : MvPolynomial ℕ ℤ := ∑ k ∈ Finset.range (g.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k
    have hG : ∀ s : ℂ, aeval (v189870 s x) G = aeval x D * Polynomial.aeval s g := by
      intro s
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      simp only [G, map_sum, map_mul, map_pow, aeval_rename, aeval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : (v189870 s x ∘ Nat.succ) = x := rfl
      have e0 : v189870 s x 0 = s := rfl
      rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    obtain ⟨r, hr, -⟩ := (hc [] []).2.2.2.2.2.2 G
    have w107972 : ∀ v : ℕ → ℂ, r.val v = aeval v G := fun v => by rw [w748205, hr]
    refine ⟨r, by rw [w107972, hG, hgt, mul_zero], ?_⟩
    by_contra w264725
    simp only [not_exists, not_not] at w264725
    apply hg
    have h0 : g.map (algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ) = 0 := Polynomial.funext fun s => by
      have h1 := w264725 s
      rw [w107972, hG] at h1
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.eval_zero]
      exact (mul_eq_zero.mp h1).resolve_left hD
    exact Polynomial.map_injective _ (algebraMap _ ℂ).injective (by rw [h0, Polynomial.map_zero])
  · rintro ⟨p, hp, t', ht'⟩
    refine ⟨(v324270 (p.val X)).map (aeval (R := ℤ) (w715738 x)).toRingHom, fun h0 => ht' ?_, ?_⟩
    · rw [w748205, ← w779153, h0, map_zero]
    · rw [w779153, ← w748205]
      exact hp

theorem w609709 (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) (w512847 : Z.Countable) :
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t := by
  have hK : Cardinal.mk (IntermediateField.adjoin ℚ (Set.range x)) ≤ Cardinal.aleph0 := by
    refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
    have : Countable (Set.range x) := (Set.countable_range x).to_subtype
    simp only [sup_le_iff, le_refl, and_true]
    exact ⟨Cardinal.mkRat.le, Cardinal.mk_le_aleph0⟩
  have hA : {t : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t}.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    exact (Algebraic.cardinalMk_le_max _ ℂ).trans (max_le hK le_rfl)
  obtain ⟨t, ht⟩ : (Z ∪ {t : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t})ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact not_countable_complex (h ▸ w512847.union hA)
  exact ⟨t, fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩

end w415147
end w439130.w618655
