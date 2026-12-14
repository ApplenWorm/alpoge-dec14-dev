module
public import P.M38399
public import P.M70478

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466
namespace w668174
open v746865 w904492
variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ} (ν : v001272 A) {𝔓 : Fin k → Finset Nat.Primes}

theorem w405602 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.w733565 ν (E.w915440 (j + 1)) - d.w733565 ν (E.w915440 j) + w322504.w553964 (E.w915440 j) * ht p - 2 * w894435 (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.w689796 ℓ ((E.v892529 (v385319 p)).step (E.w492462 - j))
        ((A.pl ℓ).v885041 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤ d.w733565 ν ((E.v892529 (v385319 p)).step (E.w492462 - j)) := by
  have hw := v746865.w797744 E.tov999155 E.fin
  have hvol := d.w001528 ν (w781849 p (j + 1)) (hw (j + 1)) _
    ((Finset.disjoint_biUnion_left Finset.univ _ _).2 fun v _ => hν v)
  rw [w079680 E hp j, w806848 E hp j, Finset.sum_biUnion fun v _ w _ hvw => hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.w689796 ℓ ((E.v892529 (v385319 p)).step
        (E.w492462 - j)) ((A.pl ℓ).v885041 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.w884184 ℓ (w781849 p (j + 1)) (E.w915440 (j + 1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ℓ _ => ?_
    have h := w806848 E hp j ▸ w194467 ℓ E d hp v (j + 1)
    nlinarith [Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [w432997 d ν hc (hw j)]

theorem v812981 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.w492462, d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤
      j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) + V j + 3 * w894435 (4 * E.w492462 + 1)) :
    d.w733565 ν (E.w915440 (2 * E.w492462)) + ht p * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) +
      (E.w492462 + (E.v892529 (v385319 p)).v463997) * ∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.w492462 ^ 2 * Real.log (2 * E.w492462) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.w492462), V j -
      d.w664959 ν (E.v892529 (v385319 p)) := by
  set G := ∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ
  set B : ℕ → ℝ := fun j => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.w689796 ℓ ((E.v892529 (v385319 p)).step (E.w492462 - j))
    ((A.pl ℓ).v885041 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 * E.w492462)) => show d.w733565 ν (E.w915440 (j + 1)) -
      d.w733565 ν (E.w915440 j) + ht p * (w322504.w553964 (E.w915440 j) - j * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j))) +
      G * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) - B j - V j - 5 * w894435 (4 * E.w492462 + 1) ≤
        d.w733565 ν ((E.v892529 (v385319 p)).step (E.w492462 - j)) by
    have hj := Finset.mem_range.1 hj
    linarith [w405602 d E ν hc hp hd hν j, hV j hj, w818903 (show 2 * j + 1 ≤ 4 * E.w492462 + 1 by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => d.w733565 ν (E.w915440 j)), ← Finset.sum_sub_distrib,
    w562135 E hp, w545664 (w093978 E hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD := d.w431786 ν (v746865.w893040 E.tov999155 E.fin (v385319 p)) (w093978 E hp)
  rw [w954041 E.w492462 (fun a => d.w733565 ν ((E.v892529 (v385319 p)).step a))] at hD
  have h0 : d.w733565 ν (E.w915440 0) = 0 := (congrArg _ (v747052.Sub.w791961 (E.w915440 0) ⊥)).trans (d.w000748 ν)
  have hB : ∑ j ∈ Finset.range (2 * E.w492462), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_comm).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [← Finset.mul_sum, v746865.w087282, v746865.w308600 ℓ (w093978 E hp) _ ((A.pl ℓ).w453492 _ (E.z v)).2.1,
      w954041 E.w492462 (fun a => A.w689796 ℓ ((E.v892529 (v385319 p)).step a) _)]
  have hm := w716618 E.w492462
  push_cast at hm hsum
  linarith

theorem w565553 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) {j : ℕ} (hj : j < 2 * E.w492462) :
    d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤
      j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) + 0 + 3 * w894435 (4 * E.w492462 + 1) := by
  have h := w778947 d hc (v746865.w797744 E.tov999155 E.fin (j + 1))
  rw [w806848 E hp j] at h
  linarith [w818903 (show j + 2 ≤ 4 * E.w492462 + 1 by omega), w075866 (j + 2)]

theorem w921741 (hp : E.w932892 (v385319 p)) {v : Fin k} (w573381 : E.w858857 v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.w492462) :
    d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤ j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) +
      (d.w592511 (w258429 (E.z v) (E.R v)) (w872344 (p.2 / p.1) (E.R v)) ((E.v892529 (v385319 p)).step (E.w492462 - j)) -
        w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * w894435 (4 * E.w492462 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [w494126.u, w573381] using w746958 E hp v
  have hle := w258125 d h₀ h (E.fin v) (E.int v)
    (v746865.w797744 E.tov999155 E.fin (j + 1)) (w479522 E w573381 (j + 1))
  rw [w806848 E hp j] at hle
  have hR : E.R v ≤ E.w492462 := Finset.single_le_sum (fun w _ => Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [w818903 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.w492462 + 1 by omega)]

theorem w819661 {y : A.M.F} {R' : ℕ} (hy : w327685 y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.w592511 (w258429 z R) (w872344 x R) (y.step (R' - j)) -
      w322504.w553964 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.w731718 y z R' R x - (R' + y.v463997) * ((R - z.v463997) * Real.log |(x : ℝ)|) := by
  rw [v622112.w731718, w954041 R' (fun a => d.w592511 (w258429 z R) (w872344 x R) (y.step a) -
      w322504.w553964 (y.step a) * (z.v463997 * Real.log |(x : ℝ)|)), ← w545664 hy, Finset.sum_mul,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end w668174
end w357961
