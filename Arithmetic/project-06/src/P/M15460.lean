module
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610.w794688
open w351061 MvPolynomial w439130.V w439130.V.w618655

private theorem w978000 {K : Type} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ≠ 0) (h₁ : x ∈ O) (h₂ : x⁻¹ ∈ O) : O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, h₁⟩).1 <|
    isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, h₂⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

private theorem w142221 (P : Pair) (b : Fin (P.M + 1)) (p q : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w874488.w806722 P b (p * q) = w874488.w806722 P b p * w874488.w806722 P b q := by
  simp only [w874488.w806722, map_mul]

theorem w492101 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w874488.w806722 P b p ∈ O := by
  unfold w874488.w806722
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hb i)

theorem w490045 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : w874488.v748001 P m k f)
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hb : ∀ i, P.x i / P.x b ∈ O) :
    ∃ p, 𝒞.w667821 p = b ∧ O.valuation (w874488.w806722 P b (𝒞.s p)) = 1 := by
  have hden : O.valuation (𝒞.den : P.K) = 1 := by
    refine w978000 O (Nat.cast_ne_zero.2 𝒞.den_pos.ne') (by simp) ?_
    simpa using hQ (𝒞.den : ℚ)⁻¹
  by_contra h
  simp only [not_exists, not_and] at h
  have hlt : O.valuation (∑ t with 𝒞.w667821 t = b, w874488.w806722 P b (𝒞.r t * 𝒞.s t)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun t ht => ?_
    have hct : 𝒞.w667821 t = b := (Finset.mem_filter.1 ht).2
    rw [w142221, map_mul]
    have hs : O.valuation (w874488.w806722 P b (𝒞.s t)) < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (w492101 P O b hb _)) (h t hct)
    calc O.valuation (w874488.w806722 P b (𝒞.r t)) * O.valuation (w874488.w806722 P b (𝒞.s t))
        ≤ 1 * O.valuation (w874488.w806722 P b (𝒞.s t)) :=
          by gcongr; exact (O.valuation_le_one_iff _).2 (w492101 P O b hb _)
      _ < 1 := by rwa [one_mul]
  rw [𝒞.partition b, hden] at hlt
  exact lt_irrefl _ hlt

theorem w584784 {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (𝒞 : w874488.v748001 P m k f)
    (O : ValuationSubring P.K) (p : Fin 𝒞.w497879) (hb : ∀ i, P.x i / P.x (𝒞.w667821 p) ∈ O)
    (hs : O.valuation (w874488.w806722 P (𝒞.w667821 p) (𝒞.s p)) = 1) (j : Fin P.r)
    (hj : O.valuation (aeval (fun i => P.x i / P.x (𝒞.w667821 p)) (P.g j)) = 1) (a : Fin 𝒞.w982453)
    (l : Fin m)
    (i : Fin P.n) : O.valuation (𝒞.u p a l i) = 1 := by
  obtain ⟨hu, hunit⟩ := 𝒞.unit p a l i
  obtain ⟨n, q, q', h₁, h₂⟩ := hunit j
  have hw : O.valuation (w874488.w806722 P (𝒞.w667821 p) (𝒞.s p * P.g j ^ n)) = 1 := by
    rw [w142221, map_mul, hs, one_mul]
    simp only [w874488.w806722, map_pow]
    rw [hj, one_pow]
  have key : ∀ y : P.K,
      O.valuation (w874488.w806722 P (𝒞.w667821 p) (𝒞.s p * P.g j ^ n) * y) ≤ 1 → y ∈ O := by
    intro y hy
    rw [map_mul, hw, one_mul] at hy
    exact (O.valuation_le_one_iff y).1 hy
  refine w978000 O hu (key _ ?_) (key _ ?_)
  · rw [h₁]; exact (O.valuation_le_one_iff _).2 (w492101 P O _ hb q)
  · rw [h₂]; exact (O.valuation_le_one_iff _).2 (w492101 P O _ hb q')

end w439130.w056610.w794688
