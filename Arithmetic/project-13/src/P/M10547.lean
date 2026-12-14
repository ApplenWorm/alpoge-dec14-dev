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
  classical
  have w907786 := d.w001528 ν (w781849 p (j + 1)) (w797744 _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := w432997 d ν hc (w797744 _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (w194467 ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, w079680 E hp, w806848 E hp] at w907786
  simp only [w806848 E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).v463997) * padicValInt ℓ (E.u v p) * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem v812981 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.w492462, d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤
      j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) + V j + 3 * w894435 (4 * E.w492462 + 1)) :
    d.w733565 ν (E.w915440 (2 * E.w492462)) + ht p * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) +
      (E.w492462 + (E.v892529 (v385319 p)).v463997) * ∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.w492462 ^ 2 * Real.log (2 * E.w492462) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.w492462), V j -
      d.w664959 ν (E.v892529 (v385319 p)) := by
  have int := w093978 E hp
  set y := E.v892529 (v385319 p)
  set L := ∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.w689796 ℓ (y.step (E.w492462 - j))
    ((A.pl ℓ).v885041 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.w492462), ((d.w733565 ν (E.w915440 (j + 1)) - d.w733565 ν (E.w915440 j)) +
      ht p * (w322504.w553964 (E.w915440 j) - j * w322504.w553964 (y.step (E.w492462 - j))) + w322504.w553964 (y.step (E.w492462 - j)) * L -
      5 * w894435 (4 * E.w492462 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.w492462), (b j + V j + d.w733565 ν (y.step (E.w492462 - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [w405602 d E ν hc hp hd hν j, hV j hj, w818903 (show 2 * j + 1 ≤ 4 * E.w492462 + 1 by omega)]
  have w607123 : ∑ j ∈ Finset.range (2 * E.w492462), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [w087282, w308600 ℓ int _ ((A.pl ℓ).w453492 _ 0).2.1, ← Finset.mul_sum,
      w954041 _ fun a => A.w689796 ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.w492462), d.w733565 ν (y.step (E.w492462 - j)) = -d.w664959 ν y := by
    rw [d.w431786 ν (w893040 _ E.fin _) int, neg_neg, w954041 _ fun a => d.w733565 ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * w894435 _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.w733565 ν (E.w915440 j), v747052.Sub.w791961 (E.w915440 0) ⊥, d.w000748,
    w562135 E hp, w545664 int, w607123, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [w716618 E.w492462]

theorem w565553 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) {j : ℕ} (hj : j < 2 * E.w492462) :
    d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤
      j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) + 0 + 3 * w894435 (4 * E.w492462 + 1) := by
  have w907786 := w778947 d hc (w797744 _ E.fin (j + 1))
  rw [w806848 E hp] at w907786
  linarith [w818903 (show j + 2 ≤ 4 * E.w492462 + 1 by omega), w075866 (4 * E.w492462 + 1)]

theorem w921741 (hp : E.w932892 (v385319 p)) {v : Fin k} (w573381 : E.w858857 v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.w492462) :
    d.w907786 (E.w915440 (j + 1)) (w781849 p (j + 1)) ≤ j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) +
      (d.w592511 (w258429 (E.z v) (E.R v)) (w872344 (p.2 / p.1) (E.R v)) ((E.v892529 (v385319 p)).step (E.w492462 - j)) -
        w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * w894435 (4 * E.w492462 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [w494126.u, w573381] using w746958 E hp v
  have range : E.R v ≤ E.w492462 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have w907786 := w258125 d h₀ h (E.fin v) (E.int v) (w797744 _ E.fin (j + 1)) (w479522 E w573381 _)
  rw [w806848 E hp] at w907786
  linarith [w818903 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.w492462 + 1 by omega)]

theorem w819661 {y : A.M.F} {R' : ℕ} (hy : w327685 y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.w592511 (w258429 z R) (w872344 x R) (y.step (R' - j)) -
      w322504.w553964 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.w731718 y z R' R x - (R' + y.v463997) * ((R - z.v463997) * Real.log |(x : ℝ)|) := by
  rw [v622112.w731718, w954041 _ fun a => d.w592511 (w258429 z R) (w872344 x R) (y.step a) -
    w322504.w553964 (y.step a) * (z.v463997 * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, w545664 hy]
  ring

end w668174
end w357961
