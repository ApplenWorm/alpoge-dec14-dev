import P.M35447
import P.M32220

namespace w439130.w902588.w647378.w753944

open w439130.w902588

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w070562 (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem w633612 (hL : w325526) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : w076961 d a) (Q : w877358 k F) (hQ : Q.v494659 0 (a Q.v901826)) {f : F} (hf : Q.v494659 0 f) :
    Q.v494659 0 (a f) := by
  have hz := Q.w768506 hL.w477299
  have h1 := (hL.w078483 k F Q Q.v901826 a d hz hl).1
  have hmem : a Q.v901826 ∈ Q.R := (hL.w130204 k F Q _).mpr hQ
  exact (hL.w130204 k F Q _).mp (h1.mpr hmem f ((hL.w130204 k F Q f).mpr hf))

theorem w042105 (hL : w325526) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : w076961 d a) (P : w877358 k F) (hP : P.v494659 0 (a P.v901826)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.v121985 f = -m) :
    ∃ r : F, P.v494659 0 r ∧ a f = f * (r - (m : F) * (a P.v901826 / P.v901826)) := by
  have w922698 := P.w768506 hL.w477299
  have w333658 : P.v901826 ≠ 0 := P.w211839 hL.w477299
  have w172296 : P.v901826 ^ m ≠ 0 := pow_ne_zero m w333658
  have hu0 : f * P.v901826 ^ m ≠ 0 := mul_ne_zero hf w172296
  have w472461 : P.v121985 (f * P.v901826 ^ m) = 0 := by
    rw [hL.w633397 k F P _ _ hf w172296, P.v182947 hL.w633397 w333658, w922698, hm]
    ring
  have w112245 : P.v494659 0 (f * P.v901826 ^ m) := Or.inr w472461.ge
  have hgi : P.v494659 0 (f * P.v901826 ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.w926864 hL.w633397 hu0, w472461, neg_zero]
  refine ⟨a (f * P.v901826 ^ m) / (f * P.v901826 ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.w058150 hL.w633397 (w633612 hL hl P hP w112245) hgi
    simpa using this
  · have hu : a (f * P.v901826 ^ m) = f * a (P.v901826 ^ m) + P.v901826 ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have w462571 := w070562 a P.v901826 m
    have w036682 : a (f * P.v901826 ^ m) / (f * P.v901826 ^ m) =
        (a f * P.v901826 + f * ((m : F) * a P.v901826)) / (f * P.v901826) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf w333658)]
      linear_combination (f * P.v901826) * hu + f ^ 2 * w462571
    rw [w036682]
    field_simp
    ring

theorem w404452 (hL : w325526) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : w076961 d a) (P : w877358 k F) (hP : P.v494659 0 (a P.v901826)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.v121985 f = -m) : P.v494659 (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := w042105 hL hl P hP hf hm
  have w333658 : P.v901826 ≠ 0 := P.w211839 hL.w477299
  have hf' : P.v494659 (-m) f := Or.inr hm.ge
  have hzi : P.v494659 (-1) P.v901826⁻¹ := by
    refine Or.inr ?_
    rw [P.w926864 hL.w633397 w333658, P.w768506 hL.w477299]
  have hm' : P.v494659 0 (m : F) := by
    have := P.w133803 hL.w041664 (m : k)
    simpa using this
  have hl' : P.v494659 (-1) ((m : F) * (a P.v901826 / P.v901826)) := by
    rw [div_eq_mul_inv]
    have := P.w058150 hL.w633397 hm' (P.w058150 hL.w633397 hP hzi)
    simpa using this
  have hb : P.v494659 (-1) (r - (m : F) * (a P.v901826 / P.v901826)) :=
    P.w305260 hL.w633397 hL.w252861 (P.w826404 (by norm_num) hr) hl'
  rw [he]
  have := P.w058150 hL.w633397 hf' hb
  simpa [sub_eq_add_neg] using this

theorem w031220 (hL : w325526) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : w076961 d a) (P : w877358 k F) (hP : P.v494659 0 (a P.v901826)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.v121985 x = -m) (w286368 : P.v121985 y = -n) :
    P.v494659 (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := w042105 hL hl P hP hx hxm
  obtain ⟨r2, w367731, w441559⟩ := w042105 hL hl P hP hy w286368
  have w759487 : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, w441559]
    ring
  have hxy : P.v494659 (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.w633397 k F P _ _ hx hy, hxm, w286368]
    omega
  have hn' : P.v494659 0 (n : F) := by simpa using P.w133803 hL.w041664 (n : k)
  have hm' : P.v494659 0 (m : F) := by simpa using P.w133803 hL.w041664 (m : k)
  have hs : P.v494659 0 ((n : F) * r1 - (m : F) * r2) :=
    P.w305260 hL.w633397 hL.w252861 (by simpa using P.w058150 hL.w633397 hn' hr1)
      (by simpa using P.w058150 hL.w633397 hm' w367731)
  rw [w759487]
  simpa using P.w058150 hL.w633397 hxy hs

end w439130.w902588.w647378.w753944
