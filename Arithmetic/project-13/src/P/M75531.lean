import P.M44110
import P.M45441
import P.M61577
import P.M58324

open scoped NNReal BigOperators
namespace w439130.E.v208099.w727035.v518328
open w439130.E w439130.E.v208099 w357961 w357961.w075803 w903466

theorem transfer : v518328 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨w971534, ly, w157196⟩ := hy
  obtain ⟨w197121, w821584, w452373⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.v345744 P y y' with hB
  have hsum := w357961.w075803.w700974.w347046 d S.hA S.one_le w971534 w197121 ly w821584 B
  have hD0 := d.w285291 (w971534.box w197121)
  have hη := S.w890138
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.v345744 P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := w357961.w075803.w992336.w380607 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP w982678 => ?_⟩
  · unfold w143928.w456622
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.v345744 P y y' ≤ S.η := not_lt.1 fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := w438137.2 ly
    have w008352 := w438137.2 w821584
    obtain ⟨h1, h2⟩ := d.w462413 one_pos w971534 w197121 my w008352 P
    have c0 := v746865.w643934 P y y'
    have w221876 : (0 : ℝ) ≤ S.w392597 := Nat.cast_nonneg _
    have w362179 : 0 ≤ 8 * (S.w392597 : ℝ) * S.η := by positivity
    have w592256 : S.v159054 ^ 2 = 8 * (S.w392597 : ℝ) * S.η := Real.sq_sqrt w362179
    have w627932 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
    have key : 8 * (S.w392597 : ℝ) * A.v345744 P y y' ≤ 8 * (S.w392597 : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [w903466.w530770, v746865.w466093] at h2'
    have d0 := dist_nonneg (x := A.w420401 P y) (y := A.w420401 P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y')
          = √(dist (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.w392597 : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.v159054 := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.w420401 P y) (A.w420401 P y') ^ 2 + S.v159054 ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 w627932]
    · nlinarith

theorem w837421 : w665495 := fun _ _ => transfer

end w439130.E.v208099.w727035.v518328
