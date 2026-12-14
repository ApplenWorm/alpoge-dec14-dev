module

public import P.M87307

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology w225407

theorem w834903 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => (∑ k, a k * rexp (-r k * u)) * D (t + u)) (Set.Ioi 0) := by
  have h : IntegrableOn (fun u => ∑ k, a k * (rexp (-r k * u) * D (t + u))) (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ => (w287658 hD (hr k) ht).const_mul (a k)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Finset.sum_mul, mul_assoc]

theorem w919347 {ι : Type*} (s : Finset ι) {n : ℕ} {a r : Fin n → ℝ}
    {D : ι → ℝ → ℝ} {L : ι → NNReal} (hr : ∀ k, 0 < r k) (hD : ∀ i, LipschitzWith (L i) (D i))
    {t : ℝ} (ht : 0 ≤ t) :
    w197371 a r (fun v => ∑ i ∈ s, D i v) t = ∑ i ∈ s, w197371 a r (D i) t := by
  unfold w197371
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => w834903 hr (hD i) ht

theorem w442717 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ) (X : ℝ) :
    w006301 (fun p => ∑ i ∈ s, a i p) X = ∑ i ∈ s, w006301 (a i) X := by
  unfold w006301
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem w062300 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (α : ι → ℝ) (t : ℝ) :
    w788793 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, w788793 (a i) (α i) t := by
  unfold w788793
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (w687988 (a i) (α i)).intervalIntegrable 0 t]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [w442717, Finset.sum_mul, Finset.sum_sub_distrib]

end w883580
