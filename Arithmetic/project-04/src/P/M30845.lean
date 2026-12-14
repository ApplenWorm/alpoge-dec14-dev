import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w738940

theorem w968506 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (w951798 _ Empty g g' P P).1 h hb, h0⟩

theorem w402103 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end w738940

theorem w738940 : w516454 := by
  intro hPL G G' w922230 w080602 w115381 w969528 g d m X hy hm
  obtain ⟨H, w152520, w954584, w329695⟩ := w115381 g d X hy
  have hG : w767388 G := w922230.1
  have hg₁ : g ≤ g * G g := Nat.le_mul_of_pos_right g (by have := hG.v269580 g; omega)
  have hy₁ : X.w889322 (g * G g) X.y :=
    ⟨hy.1.trans hg₁, fun i => w738940.w968506 hg₁ (hy.2 i)⟩
  obtain ⟨N, e, he, w477261⟩ := w969528 (g * G g) d X hy₁
  have w551961 : ∀ i, X.τ i ≠ 0 := fun i => X.basis.1.ne_zero i
  have hc : aeval X.τ H ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply w152520
    have := (injective_iff_map_eq_zero _).1 X.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have key : ∀ f, X.w232148 m f → ∀ l O, w900403 X.τ l O →
      aeval X.τ H ^ m * f / X.τ l ^ (g * G g) ∈ O := by
    intro f hf l O hO
    obtain ⟨w157548, w463900⟩ := (hPL d X O).2 l hO
    obtain ⟨u, -, hu⟩ := hf O w157548
    have hf1 : O.valuation f ≤ 1 :=
      hu.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (w463900 u)) m)
    obtain ⟨⟨-, hz⟩, w147078, -⟩ := hO 0
    have w473606 : ∀ k, k ≠ l → X.τ k ∈ O := fun k hk => by
      simpa [Function.update_of_ne hk] using hz k
    have w109798 : O.valuation (X.τ l)⁻¹ < 1 := by simpa using w147078
    have hl : 1 ≤ O.valuation (X.τ l) := le_of_lt ((Valuation.one_lt_val_iff _ (w551961 l)).2 w109798)
    have hH := w738940.w402103 O X.τ l w473606 hl H
    have w795580 : H.totalDegree * m ≤ g * G g := by
      rw [Nat.mul_comm g]; exact Nat.mul_le_mul w954584.1 hm
    have hle : O.valuation (aeval X.τ H) ^ m * O.valuation f ≤
        O.valuation (X.τ l) ^ (g * G g) :=
      calc _ ≤ (O.valuation (X.τ l) ^ H.totalDegree) ^ m * 1 :=
            mul_le_mul' (pow_le_pow_left' hH m) hf1
        _ = O.valuation (X.τ l) ^ (H.totalDegree * m) := by rw [mul_one, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ hl w795580
    rw [← O.valuation_le_one_iff, map_div₀, map_mul, map_pow, map_pow]
    have hpos : 0 < O.valuation (X.τ l) ^ (g * G g) :=
      lt_of_lt_of_le zero_lt_one (one_le_pow₀ hl)
    exact (div_le_one₀ hpos).2 hle
  set c := aeval X.τ H ^ m with w839225
  have hc' : c ≠ 0 := pow_ne_zero _ hc
  let E : w198150 := w198150.mk (K := X.K) (τ := Fin X.n) X.τ X.basis.1
  have w571516 : v074912.w353828 G := w080602.1
  have w890316 : v074912.v801307 G := w080602.2.1
  have w925897 : ∀ k, w854558 (G (g * G g)) X.τ (X.τ k) := fun k =>
    (w571516 E (g * G g) (X.y 0) (X.y 0) (hy₁.2 0) (hy₁.2 0)).2.2.2.2.1 k
  have w747348 : G g ≤ G^[1] g := le_rfl
  have w277002 : g ≤ G^[1] g := hG.w016201 1 g
  have w583709 : g * G g ≤ G^[2] g := hG.v904578 w277002 w747348
  have w462446 : G (g * G g) ≤ G^[3] g := hG.v073861 w583709
  have w810668 : G (G (g * G g)) ≤ G^[4] g := hG.v073861 w462446
  have w536209 : v992012 (G (g * G g)) (H ^ m) := by
    have := (w951798 _ Empty (G g) 0 H H).2.2.2.2.2.2.2.1 w954584 m
    refine (w951798 _ Empty _ _ (H ^ m) (H ^ m)).1 ?_ this
    calc m * G g ≤ g * G g := Nat.mul_le_mul_right _ hm
      _ ≤ G (g * G g) := (hG.v269580 _).le
  refine ⟨N, fun i => e i * c⁻¹,
    ⟨he.1.trans ((hG.w016201 0 _).trans ?_), fun i => ?_⟩, ?_⟩
  · exact w922230.le (i := 3) w462446 (by norm_num)
  · let w : Option (Fin X.n) → X.K := fun o => o.elim (e i) X.τ
    have hw : ∀ o, w854558 (G (g * G g)) E.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact w925897 k
    have hq : w913216 (G (g * G g)) w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some (H ^ m), ?_, 
        (w951798 (Fin X.n) (Option (Fin X.n)) (G (g * G g)) 0 (H ^ m)
          (H ^ m)).2.2.2.2.2.2.2.2.2.1
          w536209 some,
        ?_, ?_⟩
      · have h1 := (w951798 (Option (Fin X.n)) Empty 0 0 0 0).2.2.1 none
        exact (w951798 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.v269580 (g * G g); omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, w839225] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) (H ^ m) = c := by simp [w, Function.comp_def, w839225]
        rw [this]; simp [w]; field_simp
    have := (w890316 E (G (g * G g)) (Option (Fin X.n))).1 w (e i * c⁻¹) hw hq
    exact w738940.w968506 (w922230.le (i := 4) w810668 (by norm_num)) this
  · intro f hf
    have hx := w477261 (c * f) (w329695 m f hf) (key f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end w439130.w705092.w374723
