import P.M63534
import P.M72566

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : v827334 k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.w667821 b)} (ψ : w852357 Y b q →+* ℂ)
  {w806956 : Fin n → Derivation k K K} {z : Fin n → K}

theorem w113317 (w886360 : ∀ m, ∀ w ∈ Y.w461946 b q, w806956 m w ∈ Y.w461946 b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    ∑ m, c m * w332602 ψ (w806956 m (u * w)) =
      w332602 ψ u * ∑ m, c m * w332602 ψ (w806956 m w) +
        w332602 ψ w * ∑ m, c m * w332602 ψ (w806956 m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    w947818 ψ (w863986 hu (w886360 m w hw)) (w863986 hw (w886360 m u hu)),
    w708117 ψ hu (w886360 m w hw), w708117 ψ hw (w886360 m u hu)]
  ring

theorem w714679
    (hunit : ∀ t : Y.w667821 b, t ∉ q.asIdeal → w332602 ψ t ≠ 0)
    (hDz : ∀ m i, w806956 m (z i) = if i = m then 1 else 0)
    (w886360 : ∀ m, ∀ w ∈ Y.w461946 b q, w806956 m w ∈ Y.w461946 b q)
    (hz : ∀ i, z i ∈ Y.w461946 b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      w332602 ψ (w806956 m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * w332602 ψ (w806956 m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have w003287 : ∀ w ∈ Y.w667821 b, ∑ m, c m * w332602 ψ (w806956 m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, w801865]
    | add u w hu hw w869067 w765121 =>
      have hu' := w175805 Y b q hu
      have hw' := w175805 Y b q hw
      simp only [map_add, w947818 ψ (w886360 _ u hu') (w886360 _ w hw'), mul_add,
        Finset.sum_add_distrib, w869067, w765121, add_zero]
    | mul u w hu hw w869067 w765121 =>
      rw [w113317 ψ w886360 c (w175805 Y b q hu)
        (w175805 Y b q hw), w869067, w765121, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.w461946 b q, ∑ m, c m * w332602 ψ (w806956 m w) = 0 := by
    intro w hw
    obtain ⟨t, w710418, w895881⟩ := id hw
    have h1 := w003287 _ w895881
    have h2 := w003287 _ t.2
    rw [w113317 ψ w886360 c (w175805 Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t w710418)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (w332602 ψ), w615654, w801865, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem w772877 {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.w461946 b q) :
    (∀ m, w332602 ψ (w112940 z a m) ≠ 0) ↔ w332602 ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [w209934 ψ _ fun i _ => w526062 (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [w194566 ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, w112940]
  by_cases h : a m = 0
  · simp [h, w615654]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end w439130.w772194.v795747.w337283
