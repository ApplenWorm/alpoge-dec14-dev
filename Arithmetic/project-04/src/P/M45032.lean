import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w333909

theorem w402103 {K : Type} [Field K] (O : ValuationSubring K) {ι : Type} (y : ι → K)
    (Δ : MvPolynomial ι ℤ) (c : O.ValueGroup) (hc : 1 ≤ c) (hy : ∀ i, O.valuation (y i) ≤ c)
    (L : ℕ) (hΔ : Δ.totalDegree ≤ L) : O.valuation (aeval y Δ) ≤ c ^ L := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply Valuation.map_sum_le
  intro s hs
  rw [map_mul, map_prod]
  have h1 : O.valuation ((algebraMap ℤ K) (Δ.coeff s)) ≤ 1 := by
    rw [eq_intCast, O.valuation_le_one_iff]
    exact intCast_mem O _
  have h2 : ∏ i ∈ s.support, O.valuation (y i ^ s i) ≤ c ^ L := by
    calc ∏ i ∈ s.support, O.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, c ^ s i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hy i) _
      _ = c ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ c ^ L := by
          apply pow_le_pow_right' hc
          have := MvPolynomial.le_totalDegree hs
          exact le_trans this hΔ
  calc O.valuation ((algebraMap ℤ K) (Δ.coeff s)) * ∏ i ∈ s.support, O.valuation (y i ^ s i)
      ≤ 1 * c ^ L := mul_le_mul' h1 h2
    _ = c ^ L := one_mul _

theorem w256660 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K) {ι : Type} (y : ι → K)
    (hO : w032380 O y) (x : K) (hx : x ∈ Algebra.adjoin ℚ (Set.range y)) : x ∈ O := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hO.2 i
  | algebraMap r =>
      rw [eq_ratCast]
      exact hO.1 r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end w333909

theorem w333909 : w775232 := by
  intro hSP d L m j X b Δ hb hΔ hden a O hO
  by_cases hG : X.w767388 O
  · have w598112 : ∀ i, O.valuation (X.y i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (hG.1.2 i)
    have w289730 : O.valuation (aeval X.y Δ) ≤ 1 := by
      have := w333909.w402103 O X.y Δ 1 le_rfl w598112 L hΔ
      rwa [one_pow] at this
    obtain ⟨u, hu, hle | ⟨π, w452736, w237831, w845670⟩⟩ := hb.2 O hG
    · refine ⟨u, fun _ => hu, ?_⟩
      unfold w931289.Le at hle ⊢
      rw [map_mul, map_mul, map_pow, map_pow]
      calc O.valuation (X.y a) ^ (j * L) * (O.valuation b ^ L * O.valuation (aeval X.y Δ))
          ≤ 1 * ((O.valuation (w927390 X.D u) ^ m) ^ L * 1) :=
            mul_le_mul' (pow_le_one' (w598112 a) _) (mul_le_mul' (pow_le_pow_left' hle L) w289730)
        _ = (O.valuation (w927390 X.D u) ^ m) ^ L := by rw [one_mul, mul_one]
        _ = O.valuation (w927390 X.D u) ^ (m * L) := (pow_mul _ _ _).symm
    · cases L with
      | zero =>
        refine ⟨u, fun _ => hu, ?_⟩
        unfold w931289.Le
        simpa using w289730
      | succ L' =>
        obtain ⟨u₀, w407711, w784143⟩ := hSP d X O π hO w452736 w237831
        obtain ⟨u', hu'⟩ := hb.1 1 O hO
        refine ⟨u₀, fun _ => w407711, ?_⟩
        unfold w931289.Le at hu' w784143 ⊢
        rw [X.one, one_pow, one_mul] at hu'
        have h2 := w784143 u
        have h3 := w784143 u'
        rw [pow_one, map_mul] at h2 h3
        have h5 : O.valuation (aeval X.y Δ * b) ≤ 1 :=
          (O.valuation_le_one_iff _).2 (w333909.w256660 O X.y hG.1 _ hden)
        rw [map_mul] at h5 w845670
        rw [map_pow] at w845670
        have hA : 1 ≤ O.valuation π ^ L' * O.valuation (w927390 X.D u₀) :=
          calc (1 : O.ValueGroup)
              ≤ O.valuation π ^ (L' + 1) * O.valuation (w927390 X.D u) := w845670
            _ = O.valuation π ^ L' * (O.valuation π * O.valuation (w927390 X.D u)) := by
                rw [pow_succ, mul_assoc]
            _ ≤ O.valuation π ^ L' * O.valuation (w927390 X.D u₀) := mul_le_mul_right h2 _
        have hB := pow_le_pow_left' h3 L'
        have hW : O.valuation (w927390 X.D u') ^ L' ≤ O.valuation (w927390 X.D u₀) ^ (L' + 1) :=
          calc O.valuation (w927390 X.D u') ^ L'
              = O.valuation (w927390 X.D u') ^ L' * 1 := (mul_one _).symm
            _ ≤ O.valuation (w927390 X.D u') ^ L' *
                (O.valuation π ^ L' * O.valuation (w927390 X.D u₀)) := mul_le_mul_right hA _
            _ = (O.valuation π * O.valuation (w927390 X.D u')) ^ L' *
                O.valuation (w927390 X.D u₀) := by
                rw [mul_pow]; ac_rfl
            _ ≤ O.valuation (w927390 X.D u₀) ^ L' * O.valuation (w927390 X.D u₀) :=
                mul_le_mul_left hB _
            _ = O.valuation (w927390 X.D u₀) ^ (L' + 1) := (pow_succ _ _).symm
        rw [map_mul, map_mul, map_pow, map_pow]
        calc O.valuation (X.y a) ^ (j * (L' + 1)) *
              (O.valuation b ^ (L' + 1) * O.valuation (aeval X.y Δ))
            = O.valuation (X.y a) ^ (j * (L' + 1)) *
              (O.valuation b ^ L' * (O.valuation (aeval X.y Δ) * O.valuation b)) := by
              rw [pow_succ, mul_assoc (O.valuation b ^ L'), mul_comm (O.valuation b)]
          _ ≤ 1 * (O.valuation b ^ L' * 1) :=
              mul_le_mul' (pow_le_one' (w598112 a) _) (mul_le_mul_right h5 _)
          _ = O.valuation b ^ L' := by rw [one_mul, mul_one]
          _ ≤ (O.valuation (w927390 X.D u') ^ m) ^ L' := pow_le_pow_left' hu' L'
          _ = (O.valuation (w927390 X.D u') ^ L') ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (O.valuation (w927390 X.D u₀) ^ (L' + 1)) ^ m := pow_le_pow_left' hW m
          _ = O.valuation (w927390 X.D u₀) ^ (m * (L' + 1)) := by rw [← pow_mul, mul_comm]
  · obtain ⟨a', ha'⟩ := Finite.exists_max (fun i => O.valuation (X.y i))
    have hc : 1 ≤ O.valuation (X.y a') := by
      have := ha' 1
      rwa [X.one, map_one] at this
    obtain ⟨u, hu⟩ := hb.1 a' O hO
    refine ⟨u, fun h => absurd h hG, ?_⟩
    unfold w931289.Le at hu ⊢
    have w072802 := w333909.w402103 O X.y Δ _ hc ha' L hΔ
    rw [map_mul, map_pow] at hu
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (X.y a) ^ (j * L) * (O.valuation b ^ L * O.valuation (aeval X.y Δ))
        ≤ O.valuation (X.y a') ^ (j * L) * (O.valuation b ^ L * O.valuation (X.y a') ^ L) :=
          mul_le_mul' (pow_le_pow_left' (ha' a) _) (mul_le_mul_right w072802 _)
      _ = (O.valuation (X.y a') ^ (j + 1) * O.valuation b) ^ L := by
          rw [mul_pow, ← pow_mul, add_one_mul, pow_add, mul_comm (O.valuation b ^ L), ← mul_assoc]
      _ ≤ (O.valuation (w927390 X.D u) ^ m) ^ L := pow_le_pow_left' hu L
      _ = O.valuation (w927390 X.D u) ^ (m * L) := (pow_mul _ _ _).symm

end w439130.w705092.w374723
