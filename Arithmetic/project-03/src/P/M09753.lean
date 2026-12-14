module
public import P.M61271
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype Matrix

def w849633 {R : Type} [CommRing R] (h : R) (D : ℕ) (p : Polynomial R) : R :=
  ∑ i ∈ Finset.range (D + 1), p.coeff i * h ^ (D - i)

theorem w377915 {R K : Type} [CommRing R] [Field K] (φ : R →+* K) {h : R} (hh : φ h ≠ 0) {D : ℕ}
    {p : Polynomial R} (hp : p.natDegree ≤ D) :
    p.eval₂ φ (φ h)⁻¹ * φ h ^ D = φ (w849633 h D p) := by
  rw [Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hp), Finset.sum_mul, w849633, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, map_pow, pow_sub₀ _ hh (Finset.mem_range_succ_iff.mp hi), inv_pow]
  ring

theorem w809582 {k σ : Type} [Field k] (P : MvPolynomial σ k) :
    optionEquivLeft k σ (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w183998 {k σ : Type} [Field k] {g D : ℕ} {h : MvPolynomial σ k} (hh : h.totalDegree ≤ g)
    {Q : MvPolynomial (Option σ) k} (hQ : Q.totalDegree ≤ D) :
    (w849633 h D (optionEquivLeft k σ Q)).totalDegree ≤ D * (g + 1) := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hc : ((optionEquivLeft k σ Q).coeff i).totalDegree ≤ D - i := by
    by_cases hi' : i ≤ Q.totalDegree
    · have := totalDegree_coeff_optionEquivLeft_add_le k σ Q i hi'
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, totalDegree_zero]
      · exact Nat.zero_le _
      · rw [natDegree_optionEquivLeft]
        exact lt_of_le_of_lt (degreeOf_le_totalDegree Q none) (by omega)
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ (D - i) + (D - i) * g := add_le_add hc ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hh))
    _ = (D - i) * (g + 1) := by ring
    _ ≤ D * (g + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem w809145 : w457334 := by
  intro hH G G' hL w498103 g k σ κ _ _ _ f h F hcard hf hh ⟨a₀, ha₀⟩
  classical
  have w688451 : G (g + 2) ≤ G^[2] g := hL.1.v073861 (i := 1) (by simpa using hL.1.w188650 g)
  set β := w565234 (card (Option σ)) (g + 2) with w499597
  have hβ : β ≤ G^[2] g := (w498103 _ _ (by simp only [card_option]; omega)).trans w688451
  have hβ' : β ≤ G' g := hL.le hβ (by norm_num)
  have h1 : 1 ≤ G' g := hL.le (i := 1) (x := 1) (by have := hL.1.v269580 g; simp only [Function.iterate_one]; omega)
    (by norm_num)
  have w728137 : (β + 1) * (g + 1) ≤ G' g := by
    have h2 := hL.1.w877084 2 g
    have h3 := hL.1.w877084 3 g
    have hb1 : β + 1 ≤ G^[3] g := hL.1.v707039 (i := 2) hβ (by omega)
    exact hL.le (hL.1.v904578 (i := 3) hb1 (by omega)) (by norm_num)
  by_cases w767044 : h = 0
  · refine ⟨1, by omega, 0, by simp [w767044], fun j => by simp⟩
  obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ha₀
  simp only [smul_eq_mul] at hc₀
  let A : Matrix Unit (Option κ) (MvPolynomial (Option σ) k) :=
    Matrix.of fun _ o => o.elim (1 - X none * rename some h) fun j => rename some (f j)
  have w526915 : ∀ m i, (A m i).totalDegree ≤ g + 2 := by
    intro m i
    cases i with
    | none =>
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_rename_le (R := k) some h).trans hh
      have hX : (X none : MvPolynomial (Option σ) k).totalDegree = 1 := totalDegree_X _
      omega
    | some j => exact (totalDegree_rename_le _ _).trans ((hf j).trans (by omega))
  obtain ⟨-, w417285⟩ := hH (g + 2) k (Option σ) Unit (Option κ) A (by simp only [card_unit, card_option]; omega)
    w526915
  let x : Option κ → MvPolynomial (Option σ) k := fun o =>
    o.elim (rename some F * ∑ i ∈ Finset.range a₀, (X none * rename some h) ^ i)
      fun j => X none ^ a₀ * rename some (c₀ j)
  have hAx : ∀ u, (A *ᵥ x) u = rename some F := by
    intro u
    have hs : ∑ j, rename some (f j) * (X none ^ a₀ * rename some (c₀ j)) =
        X none ^ a₀ * (rename some h ^ a₀ * rename some F) := by
      rw [← map_pow, ← map_mul, ← hc₀, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      ring
    have hg := mul_neg_geom_sum (X none * rename some h : MvPolynomial (Option σ) k) a₀
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, A, x, Matrix.of_apply, Option.elim, hs]
    linear_combination (rename some F) * hg
  obtain ⟨x', hx', w252118⟩ := w417285 x F.totalDegree fun m => by
    rw [hAx]
    exact totalDegree_rename_le _ _
  have heq : rename some F = (1 - X none * rename some h) * x' none + ∑ j, rename some (f j) * x' (some j) := by
    have := congrFun hx' ()
    rw [hAx] at this
    rw [← this]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, A]
  set D := F.totalDegree + β with hD
  let K := FractionRing (MvPolynomial σ k)
  let φ : MvPolynomial σ k →+* K := algebraMap _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have w362033 : φ h ≠ 0 := (map_ne_zero_iff φ hφ).mpr w767044
  let Φ : MvPolynomial (Option σ) k →+* K :=
    (Polynomial.eval₂RingHom φ (φ h)⁻¹).comp (optionEquivLeft k σ).toRingEquiv.toRingHom
  have hΦ : ∀ P, Φ (rename some P) = φ P := fun P => by
    simp [Φ, w809582]
  have w412930 : Φ (X none) = (φ h)⁻¹ := by simp [Φ]
  have key := congrArg Φ heq
  simp only [map_add, map_mul, map_sub, map_one, map_sum, hΦ, w412930, inv_mul_cancel₀ w362033, sub_self,
    zero_mul, zero_add] at key
  let c : κ → MvPolynomial σ k := fun j => w849633 h D (optionEquivLeft k σ (x' (some j)))
  have hc : ∀ j, Φ (x' (some j)) * φ h ^ D = φ (c j) := fun j =>
    w377915 φ w362033 (by
      change (optionEquivLeft k σ (x' (some j))).natDegree ≤ D
      rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans (w252118 _))
  refine ⟨D, by omega, c, hφ ?_, fun j => (w183998 hh (w252118 _)).trans ?_⟩
  · rw [map_mul, map_pow, key, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hc j]
    ring
  · have : F.totalDegree + β ≤ (F.totalDegree + 1) * (β + 1) := by nlinarith
    calc (F.totalDegree + β) * (g + 1) ≤ (F.totalDegree + 1) * (β + 1) * (g + 1) := Nat.mul_le_mul_right _ this
      _ = (F.totalDegree + 1) * ((β + 1) * (g + 1)) := by ring
      _ ≤ (F.totalDegree + 1) * G' g := Nat.mul_le_mul_left _ w728137
      _ = G' g * (F.totalDegree + 1) := by ring

end w439130.w364882
