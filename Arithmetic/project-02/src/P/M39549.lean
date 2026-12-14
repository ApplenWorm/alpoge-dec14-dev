import P.M09808
import P.M50120
import P.M32220

namespace w439130.w902588.Pair.w094157

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [w030724 k F]
  [w030724 k F']

theorem v767216 (hL : w325526) (P : w877358 k F) : P.val (0 : F) = 0 := by
  have h := P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (0 : k)
  rwa [map_zero] at h

theorem w649366 (hL : w325526) (P : w877358 k F) {a : F} (h : P.v494659 1 a) :
    P.val a = 0 :=
  P.v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526 (by simpa using h)

theorem w950957 (hL : w325526) (P : w877358 k F) {a : F} (ha : a ≠ 0)
    (h : P.v121985 a = 0) : P.val a ≠ 0 := by
  intro w573381
  have h1 := P.w086193 hL.w701526 (Or.inr h.ge : P.v494659 0 a)
  rw [w573381, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem w915806 (hL : w325526) (P : w877358 k F) {a : F} (ha : P.v494659 0 a)
    (h : P.val a = 0) : P.v494659 1 a := by
  simpa [h] using P.w086193 hL.w701526 ha

theorem v210575 (hL : w325526) (P : w877358 k F) {a : F} (ha : P.v494659 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.v939105 hL.w633397 hL.w252861 hL.w041664 hL.w701526
    (P.w133803 hL.w041664 c) ha, P.w154774 hL.w633397 hL.w252861 hL.w041664 hL.w701526]

theorem w870500 (hL : w325526) (U : Submodule k (F × F')) (x : w877358 k F) (y : w877358 k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.v494659 0 u.1 ∧ y.v494659 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.v494659 0 q.1 ∧ y.v494659 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.w633397
  have hA := hL.w252861
  have hC := hL.w041664
  have hV := hL.w701526
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.w133803 hC c, y.w133803 hC c, ?_⟩
    rw [x.w154774 hM hA hC hV, y.w154774 hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨w094685, w423175, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.w058150 hM w094685 hu1, by simpa using y.w058150 hM w423175 hu2, ?_⟩
      rw [y.v939105 hM hA hC hV w423175 hu2, x.v939105 hM hA hC hV w094685 hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨w094685, w423175, hq3⟩ := hq
      obtain ⟨hr1, w367731, w347094⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ w094685 hr1, hA k F' y 0 _ _ w423175 w367731, ?_⟩
      rw [y.v854966 hM hA hC hV w423175 w367731, x.v854966 hM hA hC hV w094685 hr1, mul_add, mul_add, hq3, w347094]

end w439130.w902588.Pair.w094157
