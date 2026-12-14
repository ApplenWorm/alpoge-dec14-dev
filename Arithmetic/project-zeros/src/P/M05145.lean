module
public import P.M47964
import P.M99299
import P.M74262
import P.M07097
import P.M44585
import P.M50574

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field
open w357961 w903466 w904492

theorem w628217.w114857 {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {N : w322504.{0} K} (ξ : w628217 Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.v892529 x) Φ ^ 2 ≤ w225675 Φ ^ 2 + w225675 ξ ^ 2 - 2 * w628217.v748064 x (a₀ • Φ) ξ / a₀ := by
  have h1 := w628217.w863831 (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [w903466.w126598] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : w628217.v748064 x (a₀ • Φ) ξ / a₀ ≤ w530770 Φ (ξ.v892529 x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [w903466.v758105, w628217.w528274, w903466.w044525 (ξ.v892529 x) Φ, mul_div_assoc]
  linarith

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w091330 {k : ℕ} (D : w904492.v999155 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (w637941 P)} (hgx : g.map ι = w004295 x)
    (hoff : D.w932892 (w110438 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.v166931 D.v565840 x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.w420401 ((k : ℝ≥0)⁻¹ • D.v565840.v892529 (w110438 (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840)) / ((k : ℝ) * a₀ ^ 2) ≤
      w628217.v748064 x (t • Φ) (Z.w473205 D.v565840 k a₀) := by
  have w578897 : 1 ≤ k := by omega
  have w532320 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have w942730 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have w557112 : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := w177853 D hk w557112 hoff (k : ℝ≥0) (by push_cast; linarith) w532320 D.v565840
  rw [w569116.w439138 (c := D.v565840) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.w093978 hoff.1
  have w181890 : (D.w492462 : ℝ) ≤ k * R₀ := by
    have : D.w492462 ≤ k * R₀ := by
      unfold w904492.v999155.w492462
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero w532320
  have hlo : ((k : ℝ≥0)⁻¹ • D.v565840.v892529 (w110438 (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [w560912.w927538 hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.v565840.v892529 (w110438 (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.v565840.v892529 (w110438 (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [w560912.w927538 hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.v565840.v892529 (w110438 (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast w578897
    nlinarith
  have w418967 := Z.w016198 D.v565840 hg hgx hlo hhi (q := q) (by omega)
  have hlip := w628217.w887848 (ξ := Z.w637387 D.v565840) (s := x)
    (z := Z.w420401 ((k : ℝ≥0)⁻¹ • D.v565840.v892529 (w110438 (toF g)))) (z' := a₀ • Φ)
  have hn := w903466.w603083 (Z.w637387 D.v565840)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840) ≤
      w628217.v748064 x (a₀ • Φ) (Z.w637387 D.v565840) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have w846707 : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst w846707
    rw [w903466.v720974, w628217.w831344]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have w702938 : v767560.w281695 (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [w903466.w539883.w976422 _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have w857340 := w628217.w508263 (ξ := Z.w473205 D.v565840 k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at w857340
    rw [w702938, w628217.w831344, mul_zero, zero_add, Z.w744957] at w857340
    have w048101 : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [w048101] at w857340
    have hka : (0 : ℝ) < k * a₀ := mul_pos w942730 ha'
    calc (t : ℝ) * (w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840)) / (k * a₀ ^ 2)
        = (t / a₀) * ((w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (w628217.v748064 x (a₀ • Φ) (Z.w637387 D.v565840) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ w628217.v748064 x (t • Φ) (Z.w473205 D.v565840 k a₀) := w857340

theorem w247868 {k : ℕ} (D : w904492.v999155 M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (w637941 P)}
    (hgx : g.map ι = w004295 x) (hoff : D.w932892 (w110438 (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.v166931 D.v565840 x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.w420401 ((k : ℝ≥0)⁻¹ • D.v565840.v892529 (w110438 (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.w473205 D.v565840 k a₀).v892529 x) Φ ^ 2 ≤ w225675 Φ ^ 2 + w225675 (Z.w473205 D.v565840 k a₀) ^ 2 -
      2 * ((w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.w091330 D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := w628217.w114857 (Z.w473205 D.v565840 k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840)) / ((k : ℝ) * a₀ ^ 2) ≤
      w628217.v748064 x (a₀ • Φ) (Z.w473205 D.v565840 k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (w225675 (D.v565840.v892529 (w110438 (toF g))) ^ 2 / k - Or - e₁ * w225675 (Z.w637387 D.v565840)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end w507421

end w883580.Field
