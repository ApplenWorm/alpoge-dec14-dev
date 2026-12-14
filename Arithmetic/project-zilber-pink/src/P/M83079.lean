module

public import P.M04735
public import P.M84252

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466

theorem w337537 {A : v746865} (h : w062931 A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).v885041 (s • z)) ≤
      s * w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048 + 2 * w225675 y.w219048 := by
  set v := A.pl P with w573381
  have hm : v296260 (A.M.Sub Unit) = 1 := v.w136977
  have hy0 : 0 ≤ w225675 y.w219048 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * w225675 y.w219048 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp w560912.w524577 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have w579870 : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := w497333 h P y z₀ hfin s
  have w247376 : dist (v.v885041 (s • z)) (v.v885041 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.w453492 _ _).1).trans ((w560912.w473092 hm _ _).trans (le_of_eq (w903466.w889043 s z z₀)))
  have h1 := w213709 v y (v.w453492 (s • z) (s • z)).2.1 (v.w453492 (s • z₀) (s • z₀)).2.1
  have w860464 : v.b y (v.v885041 (s • z)) ≤ v.b y (v.v885041 (s • z₀)) + w225675 y.w219048 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left w247376 hy0]
  have h3 := w000746 (A.w420401 P y).w219048 (A.w420401 P z₀).w219048 (A.w420401 P z).w219048
  have hdr : dist (A.w420401 P z₀).w219048 (A.w420401 P z).w219048 ≤ dist z z₀ := by
    rw [w897618, w897618]
    have h4 := (v746865.w586893 P).dist_le_mul z₀.w219048 z.w219048
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((w560912.w473092 hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : w225675 (A.w420401 P y).w219048 = w225675 y.w219048 := by
    rw [w897618, v746865.w466093]
  rw [hnr] at h3
  have h5 : w530770 (A.w420401 P y).w219048 (A.w420401 P z₀).w219048 ≤ w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048 + w225675 y.w219048 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have w911673 : (s : ℝ) * w530770 (A.w420401 P y).w219048 (A.w420401 P z₀).w219048 ≤
      s * w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048 + s * (w225675 y.w219048 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * w225675 y.w219048 * dist z z₀ ≤ ε := by
    have w376869 : 2 * s * w225675 y.w219048 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) w579870
    have w004267 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, w860464, w911673, h7]

end w883580
