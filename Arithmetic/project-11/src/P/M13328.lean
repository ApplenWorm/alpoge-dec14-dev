import P.M18426
import P.M45441
import P.M61577
import P.M58324

namespace w403962.w982958

open w357961 w357961.w075803 w903466

def w183171 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (y y' : A.M.F), S.w623600 y → S.w623600 y' →
    S.w992336 S.w068945 fun P => A.v345744 P y y' ≤ S.η ∧
      dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ≤ S.w675907 ∧
      dist y y' ≤ dist (A.w420401 P y) (A.w420401 P y') + S.w675907 ∧
      w530770 (A.w420401 P y) (A.w420401 P y') ≤ w530770 y y' + S.w675907 ^ 2 / 2

theorem w635890 : w183171 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨w971534, ly, w215061⟩ := hy
  obtain ⟨w197121, w821584, w641330⟩ := hy'
  set B : Finset Nat.Primes := S.w473136.filter fun P => S.η < A.v345744 P y y'
  have hsum := w700974.w347046 d S.w872210 S.w366885 w971534 w197121 ly w821584 B
  have hD0 := d.w285291 (w971534.box w197121)
  have hη := S.w890138
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.v345744 P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := w992336.w380607 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP w982678 => ?_⟩
  · unfold w361980.w068945
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.v345744 P y y' ≤ S.η := not_lt.1 fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.w462413 one_pos w971534 w197121 (w438137.2 ly) (w438137.2 w821584) P
  have c0 := v746865.w643934 P y y'
  have w362179 : 0 ≤ 8 * (S.w128037 : ℝ) * S.η := by positivity
  have w592256 : S.w675907 ^ 2 = 8 * (S.w128037 : ℝ) * S.η := Real.sq_sqrt w362179
  have w627932 : 0 ≤ S.w675907 := Real.sqrt_nonneg _
  have key : 8 * (S.w128037 : ℝ) * A.v345744 P y y' ≤ 8 * (S.w128037 : ℝ) * S.η := by gcongr
  simp only [w903466.w530770, v746865.w466093] at h2
  have d0 := dist_nonneg (x := A.w420401 P y) (y := A.w420401 P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.w420401 P y) (A.w420401 P y') ^ 2 + S.w675907 ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 w627932]
  · simp only [w903466.w530770, v746865.w466093]
    nlinarith

end w403962.w982958
