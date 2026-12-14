module
public import P.M53242
public import P.M18766
public import P.M91655
import P.M67438
import P.M93060
import P.M56492
import P.M99299
import P.M74262

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w904492

theorem w529586 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    w110438 g ≠ 0 := by
  intro h0
  simp only [w110438, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w127729 {k : ℕ} (D : w904492.v999155 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x)
    (hoff : D.w932892 (w110438 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.w420401 ((k : ℝ≥0)⁻¹ • D.v565840.v892529 (w110438 (toF g)))) ((k : ℝ≥0)⁻¹ • Z.w520393 D.v565840 (w110438 (w004295 x))) ^ 2 ≤
      2 * Z.v166931 D.v565840 x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have w418463 : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (w004295 x).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hp0 : w110438 (toF (𝔽 := 𝔽) g) ≠ 0 := w529586 w418463
  have w190203 : w110438 (w004295 x) ≠ 0 := w529586 hd
  set H := D.v565840.v892529 (w110438 (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.w520393 D.v565840 (w110438 (w004295 x)) with hF
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w532320 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have w026106 : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero w532320
  have h1 := w177853 D hk w418463 hoff (k : ℝ≥0) (by push_cast; linarith) w532320 D.v565840
  have w833458 := D.w093978 hp0
  have w181890 : (D.w492462 : ℝ) ≤ k * R₀ := by exact_mod_cast w421101 D hR
  have w053627 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [w560912.w927538 w026106]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← w833458.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← w833458.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.w240791 D.v565840 hg hgx hlo hhi (q := q) (by omega)
  have h3 := w569116.w863831 hd (Z.w369857 D.v565840) (Z.w420401 ((k : ℝ≥0)⁻¹ • H))
  have w826622 : (Z.w369857 D.v565840).v892529 (w110438 (w004295 x)) = F := rfl
  rw [w826622] at h3
  have w477050 : D.v565840.w545985 D.v565840 = w225675 H ^ 2 := w569116.w439138 D.v565840 hp0
  have w484146 : w225675 F ^ 2 = w225675 H ^ 2 := by
    rw [w560912.w748461, w560912.w748461, hF, Z.w426737 D.v565840 w190203 hp0]
  have hny : w225675 (Z.w420401 ((k : ℝ≥0)⁻¹ • H)) = w225675 ((k : ℝ≥0)⁻¹ • H) := (Z.w194888 _).2
  rw [w903466.v758105, hny, w889675, w889675, w659468]
  rw [w477050] at h1
  set y := Z.w420401 ((k : ℝ≥0)⁻¹ • H)
  have w860707 : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [w860707]
  have w643375 : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [w643375] at h1
  have hip : w225675 H ^ 2 / k - Z.v166931 D.v565840 x q ≤ w530770 y F := by linarith
  have w058584 : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ w306636.ne'
  have key : ((k : ℝ)⁻¹ * w225675 H) ^ 2 + ((k : ℝ)⁻¹ * w225675 F) ^ 2 - 2 * ((k : ℝ)⁻¹ * w530770 y F) =
      (k : ℝ)⁻¹ * (2 * (w225675 H ^ 2 / k - w530770 y F)) := by
    rw [mul_pow, mul_pow, w484146]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 w306636
  calc (k : ℝ)⁻¹ * (2 * (w225675 H ^ 2 / k - w530770 y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.v166931 D.v565840 x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.v166931 D.v565840 x q / k := by field_simp

end w507421

end w883580.Field
