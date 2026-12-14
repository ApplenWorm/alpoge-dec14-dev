module

public import P.M04735
public import P.M78089
public import P.M07387
public import P.M88122
public import P.M99878
public import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466

theorem w897618 {A : v746865} (P : Nat.Primes) (y : A.M.F) : (A.w420401 P y).w219048 = A.w420401 P y.w219048 := by
  simp only [w560912.w219048, v746865.w194888, v746865.w997375]

theorem w213709 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) (y : w560912 𝔏) {n n' : v.T.tow738040.X}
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

theorem w497333 {A : v746865} (h : w062931 A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).v885041 (s • z)) ≤
      s * w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048 + 2 * w225675 y.w219048 := by
  set v := A.pl P with w573381
  have hm : v296260 (A.M.Sub Unit) = 1 := v.w136977
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.v189190 1 0 one_pos with hz'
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
  have h1 := w213709 v y (v.w453492 w w).2.1 (v.w453492 z' z').2.1
  have hy0 : 0 ≤ w225675 y.w219048 := dist_nonneg
  have w860464 : v.b y (v.v885041 w) ≤ v.b y (v.v885041 z') + w225675 y.w219048 := by nlinarith
  have h2 : v.b y (v.v885041 z') ≤ w530770 (A.w420401 P y).w219048 (A.w420401 P z').w219048 := h P y z' w833208 w552693
  have h3 := w000746 (A.w420401 P y).w219048 (A.w420401 P z').w219048 (A.w420401 P w).w219048
  have hdr : dist (A.w420401 P z').w219048 (A.w420401 P w).w219048 ≤ 1 := by
    rw [w897618, w897618]
    have h4 := (v746865.w586893 P).dist_le_mul z'.w219048 w.w219048
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((w560912.w473092 hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : w225675 (A.w420401 P y).w219048 = w225675 y.w219048 := by
    rw [w897618, v746865.w466093]
  have w221939 : (A.w420401 P w).w219048 = s • (A.w420401 P z).w219048 := by
    rw [hw, v746865.w817772, w560912.w500733]
  rw [w221939, w659468, hnr] at h3
  rw [w221939] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end w883580
