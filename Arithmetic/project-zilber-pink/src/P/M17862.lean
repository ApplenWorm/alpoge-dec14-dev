module

public import P.M10891
public import P.M19234
public import P.M56492
public import P.M93060
public import P.M07387
public import P.M88122
public import P.M99878
public import P.M10674

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v640539
open w357961 w903466
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

theorem w442131 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) (y : w560912 𝔏) {n n' : v.T.tow738040.X}
    (hn : v.w907786 n = 0) (hn' : v.w907786 n' = 0) : v.b y n ≤ v.b y n' + w225675 y.w219048 * dist n n' := by
  have w055743 : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.w459121 0 m
    rw [w560912.w598705] at h
    have h0 : w225675 (0 : w560912 𝔏) = 0 := by simp [w225675]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.w453492 y 0).2.2.2.2) n n' hn hn'
  rw [w055743, w055743, sub_zero, sub_zero, w560912.w598705] at h
  have h' : dist y.w219048 0 = w225675 y.w219048 := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem w085434 (Z : w507421 B ι R) (y y' : M.F) :
    dist (Z.w420401 y).w219048 (Z.w420401 y').w219048 ≤ dist y y' := by
  rw [← Z.w767305, ← Z.w767305]
  exact (Z.w429674 _ _).trans (w560912.w473092 B.v485645.w136977 y y')

theorem w802703 (Z : w507421 B ι R) (y : M.F) : w225675 (Z.w420401 y).w219048 = w225675 y.w219048 := by
  rw [← Z.w767305]
  exact (Z.w194888 _).2

theorem w859342 (Z : w507421 B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.v485645.b y (B.v485645.v885041 (s • z)) ≤ s * w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 + 2 * w225675 y.w219048 := by
  set v := B.v485645 with w573381
  have hm : v296260 (M.Sub Unit) = 1 := v.w136977
  set w : M.F := s • z with hw
  set z' : M.F := w.v189190 1 0 one_pos with hz'
  have w795877 : (Set.range w.step).Finite := w560912.w534226 hz s
  have w833208 : (Set.range z'.step).Finite := by
    refine w795877.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (w560912.w722726 1 0 one_pos w a).symm⟩
  have w552693 : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', w560912.w722726]
  have hd : dist w z' ≤ 1 := by
    have h1 := w560912.w756577 (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have w247376 : dist (v.v885041 w) (v.v885041 z') ≤ 1 :=
    ((v.w453492 w z').1).trans ((w560912.w473092 hm w z').trans hd)
  have h1 := w442131 v y (v.w453492 w w).2.1 (v.w453492 z' z').2.1
  have hy0 : 0 ≤ w225675 y.w219048 := dist_nonneg
  have w860464 : v.b y (v.v885041 w) ≤ v.b y (v.v885041 z') + w225675 y.w219048 := by nlinarith
  have h2 : v.b y (v.v885041 z') ≤ w530770 (Z.w420401 y).w219048 (Z.w420401 z').w219048 := w974764 Z y w833208 w552693
  have h3 := w000746 (Z.w420401 y).w219048 (Z.w420401 z').w219048 (Z.w420401 w).w219048
  have hdr : dist (Z.w420401 z').w219048 (Z.w420401 w).w219048 ≤ 1 := by
    refine (w085434 Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have w221939 : (Z.w420401 w).w219048 = s • (Z.w420401 z).w219048 := by
    rw [hw, Z.w817772, w560912.w500733]
  rw [w221939, w659468, w802703] at h3
  rw [w221939] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem w337537 (Z : w507421 B ι R) (y z : M.F) (s : ℝ≥0) :
    B.v485645.b y (B.v485645.v885041 (s • z)) ≤ s * w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 + 2 * w225675 y.w219048 := by
  set v := B.v485645 with w573381
  have hm : v296260 (M.Sub Unit) = 1 := v.w136977
  have hy0 : 0 ≤ w225675 y.w219048 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * w225675 y.w219048 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp w560912.w524577 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have w579870 : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := w859342 Z y z₀ hfin s
  have w247376 : dist (v.v885041 (s • z)) (v.v885041 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.w453492 _ _).1).trans ((w560912.w473092 hm _ _).trans (le_of_eq (w903466.w889043 s z z₀)))
  have h1 := w442131 v y (v.w453492 (s • z) (s • z)).2.1 (v.w453492 (s • z₀) (s • z₀)).2.1
  have w860464 : v.b y (v.v885041 (s • z)) ≤ v.b y (v.v885041 (s • z₀)) + w225675 y.w219048 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left w247376 hy0]
  have h3 := w000746 (Z.w420401 y).w219048 (Z.w420401 z₀).w219048 (Z.w420401 z).w219048
  have hdr : dist (Z.w420401 z₀).w219048 (Z.w420401 z).w219048 ≤ dist z z₀ := by
    refine (w085434 Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [w802703] at h3
  have h5 : w530770 (Z.w420401 y).w219048 (Z.w420401 z₀).w219048 ≤ w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 + w225675 y.w219048 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have w911673 : (s : ℝ) * w530770 (Z.w420401 y).w219048 (Z.w420401 z₀).w219048 ≤
      s * w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 + s * (w225675 y.w219048 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * w225675 y.w219048 * dist z z₀ ≤ ε := by
    have w376869 : 2 * s * w225675 y.w219048 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) w579870
    have w004267 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, w860464, w911673, h7]

end w883580.Field.v640539
