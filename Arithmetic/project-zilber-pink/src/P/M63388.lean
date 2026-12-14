module
public import P.M91876
public import P.M48227
public import P.M77060
public import P.M11661
public import P.M67438

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace w883580.Field
open w357961 w903466 w904492

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w070871 (𝔟 : w657597 M) (s : O) (E : ℝ) : 0 ≤ B.w630965 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem w299969 {ι : O →+* w637941 P} {w452652 : w322504.{0} (w637941 P)} (Z : w507421 B ι w452652) {k : ℕ} (D : v999155 M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (w391890 : u - u' ∈ 𝔓)
    (hu : D.w932892 (algebraMap O 𝔽 u, 1)) (hu' : D.w932892 (algebraMap O 𝔽 u', 1)) :
    dist (B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 u, 1)).w219048))
        (B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 u', 1)).w219048)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.v166931 D.v565840 ((ι u : w637941 P) : OnePoint (w637941 P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.w491551 Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set w363707 : ℝ := Z.v166931 D.v565840 ((ι u : w637941 P) : OnePoint (w637941 P)) q with w868129
  set I : ℝ := ∫ a, B.w630965 (D.v565840.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set w488775 : ℝ := (4 * q ^ 2 * D.w492462 + 2 * ((R₀ + 1 : ℕ) : ℝ) * w363707) / q with w259668
  set S : ℝ := 4 * R₀ + 2 * w488775 / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.w070871 _ _ _
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w480655 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ w488775 := le_trans hI0 hi
    positivity
  have w022361 : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.w932892 (algebraMap O 𝔽 t, 1) →
      dist (B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 t, 1)).w219048))
        (B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 s, 1)).w219048)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.w897078 D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ w022361) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ w391890 (Ideal.mul_mem_right _ _ w022361)) hu'
  set w766109 := B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 u, 1)).w219048)
  set w539667 := B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 u', 1)).w219048)
  set xs := B.v485645.v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 (algebraMap O 𝔽 s, 1)).w219048)
  have w631905 : dist w766109 w539667 ≤ dist w766109 xs + dist w539667 xs := by
    simpa [dist_comm xs w539667] using dist_triangle w766109 xs w539667
  have hsq : dist w766109 w539667 ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := w766109) (y := xs)
    have hb := dist_nonneg (x := w539667) (y := xs)
    have h0 := dist_nonneg (x := w766109) (y := w539667)
    nlinarith [sq_nonneg (dist w766109 xs - dist w539667 xs)]
  refine le_trans hsq ?_
  have w181890 : (D.w492462 : ℝ) ≤ k * R₀ := by exact_mod_cast w421101 D hR
  have hsplit : 2 * w488775 / k = 8 * q * D.w492462 / k + 4 * (R₀ + 1) * w363707 / (q * k) := by
    rw [w259668]; push_cast; field_simp; ring
  have w376869 : 8 * q * (D.w492462 : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ w306636]; nlinarith
  have w221876 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end v640539
end w883580.Field
