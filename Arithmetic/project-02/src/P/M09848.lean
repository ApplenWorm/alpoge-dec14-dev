import P.M40050

namespace w439130.w902588.v581810

open scoped Classical

namespace w831506

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w007175 (hC : w325526) (X : Frame k F) (P : w877358 k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.v494659 (0 - 2 * X.K P) q := by
  have h := (hC.w335429 k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end w831506

open w831506 in
theorem w328704 : w437974 := by
  intro hC w475310 w617083 k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.w633397
  unfold w076561
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨w081924, -, -, -, w112245, -, -, -, hK, hres⟩ := w475310 k F X P (z P) hz
    have w484628 := P.w768506 hC.w477299
    have hdiff := ((w617083 k F X d a hl).2 P (z P) hz).2.2.1 P.v901826 w484628
    have w423175 := w007175 hC X P hq
    have w728137 : P.v494659 (0 - 1 * X.K P) (q * (a P.v901826 / X.D P.v901826 - a (z P) / X.D (z P))) := by
      have := P.w058150 hM w423175 hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 w728137
    have w579418 := (w112245 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.v901826 / X.D P.v901826 / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.v901826 / X.D P.v901826 - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, w081924, w579418, add_zero]
  · intro P hP
    by_contra w883164
    apply hP
    have w484628 := P.w768506 hC.w477299
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := w475310 k F X P P.v901826 w484628
    have w423175 := (hK 2 0 q).1 (w007175 hC X P hq)
    have h1 : P.v494659 0 (q / X.D P.v901826 ^ (2 : ℤ) * a P.v901826) := by
      simpa using P.w058150 hM w423175 (hp.2 P w883164)
    have h2 : P.v494659 (0 - 1 * X.K P) (q * a P.v901826 / X.D P.v901826) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.w921809 k F X P _ (by simpa using h2)

end w439130.w902588.v581810
