module
public import P.M61271
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype Matrix
open scoped Nat

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w102704 {R S κ : Type} [CommRing R] [CommRing S] (F : R →+* S) (f : κ → R) {p : R}
    (hp : p ∈ Ideal.span (Set.range f)) : F p ∈ Ideal.span (Set.range (F ∘ f)) := by
  have := Ideal.mem_map_of_mem F hp
  rwa [Ideal.map_span, ← Set.range_comp] at this

theorem w046648 {Λ : Type} [CommRing Λ] {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (hM : IsUnit ((M ! : ℕ) : Λ)) : IsUnit (N : Λ) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hN hNM)) hM

theorem w678756 : w301770 := by
  intro G G' hL hSM hS g σ κ _ _ f h hcard hf hh hreg Λ _ hunit x hx
  have hG := hL.1
  have h1 : g + 2 ≤ G^[1] g := hG.w188650 g
  have h2 : G (g + 2) ≤ G^[2] g := hG.v073861 h1
  have h3 : G (G (g + 2)) ≤ G^[3] g := hG.v073861 h2
  have hg2 : g + 2 ≤ G (g + 2) := hG.w188650 (g + 2) |>.trans' (by omega)
  have hB' : G (g + 2) ≤ G' g := hL.le h2 (by norm_num)
  have hN' : G (G (g + 2)) ≤ G' g := hL.le h3 (by norm_num)
  obtain ⟨m, B, hBs, hAB, w434634⟩ := hSM (g + 2) σ Unit Unit κ (Matrix.of fun _ _ => h) f
    ⟨by simp only [card_unit]; omega, fun _ _ => w586498 (by omega) hh⟩ (by omega)
    (fun j => w586498 (by omega) (hf j))
  have w765329 : IsUnit (((G (g + 2))! : ℕ) : Λ) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hB')) hunit
  obtain ⟨z, hz⟩ := w434634 Λ w765329 (fun _ => x) (fun _ => by
    simpa [Matrix.mulVec, dotProduct] using hx)
  have hgen : ∀ j, w110843 Λ (B () j) ∈ w021699 Λ f := by
    intro j
    have hj : h * B () j ∈ Ideal.span (Set.range f) := by
      simpa [Matrix.mul_apply] using hAB () j
    have hQ : w110843 ℚ (B () j) ∈ w021699 ℚ f := by
      apply hreg
      have := w102704 (w110843 ℚ) f hj
      rw [map_mul] at this
      exact this
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hQ
    obtain ⟨N, y, w595136, w729679, -, hy⟩ := hS (G (g + 2)) σ Unit κ (Matrix.of fun _ k => f k) (fun _ => B () j)
      ⟨by simp only [card_unit]; omega, fun _ k => w586498 (by omega) (hf k)⟩
      (fun _ => hBs.2 () j)
      ⟨c, by funext u; simp [Matrix.mulVec, dotProduct, ← hc, mul_comm]⟩
    have w226333 : (N : MvPolynomial σ Λ) * w110843 Λ (B () j) ∈ w021699 Λ f := by
      have e := congrArg (w110843 Λ) (congrFun hy ())
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, map_sum, map_mul, map_natCast,
        nsmul_eq_mul] at e
      rw [← e]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have w070485 : IsUnit (N : MvPolynomial σ Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial σ Λ)]
      exact (w046648 w595136 (w729679.trans hN') hunit).map C
    exact (Ideal.unit_mul_mem_iff_mem _ w070485).1 w226333
  have hxz := congrFun hz ()
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hxz
  rw [← hxz]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hgen j)

end w439130.w364882
