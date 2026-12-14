module
public import P.M11227

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  exact ⟨H, w152520, w461152.w586498 h w954584, w708344⟩

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using w461152.w191211 (σ := σ) (g := g) 1 (by simpa using Nat.one_le_two_pow)

private theorem w731817 {ν K : Type} [Field K] [CharZero K] {v : ν → K} (w573381 : AlgebraicIndependent ℚ v) :
    Function.Injective (aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) := by
  intro p q hpq
  refine map_injective (algebraMap ℤ ℚ) (fun a b h => by simpa using h)
    (algebraicIndependent_iff_injective_aeval.1 w573381 ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

theorem w557708 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) {K τ ν : Type} [Field K] [CharZero K] [Finite τ]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (v : ν → K) (w573381 : AlgebraicIndependent ℚ v) {g m : ℕ}
    (hgm : g ≤ m) (hvs : ∀ t, w854558 m y (v t)) (x : K)
    (hx : w854558 g v x) : w854558 (G^[4] m) y x := by
  classical
  have := Fintype.ofFinite τ
  have w890316 : v074912.v801307 G := hT.1.2.1
  let E : w198150 := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  let φ : MvPolynomial ν ℤ →+* K := ((aeval v : MvPolynomial ν ℤ →ₐ[ℤ] K) : MvPolynomial ν ℤ →+* K)
  let Q := optionEquivLeft ℤ ν H
  have hQb : w596923 g Q := w461152.w670129 w954584
  let R : Polynomial K := Q.map φ
  have w221876 : R ≠ 0 := by
    intro h
    refine w152520 ((optionEquivLeft ℤ ν).injective ?_)
    rw [map_zero]
    exact Polynomial.map_injective φ (w731817 w573381) (h.trans (Polynomial.map_zero φ).symm)
  have w795580 : R.natDegree ≤ G m := Polynomial.natDegree_map_le.trans (hQb.1.trans (hgm.trans (hG.v269580 m).le))
  have w000881 : R.eval x = 0 := by
    rw [Polynomial.eval_map, w461152.w468602]
    exact w708344
  have w639332 : ∀ i, w854558 (G m) E.y (R.coeff i) := by
    intro i
    rw [Polynomial.coeff_map]
    refine (w890316 E m ν).1 v (φ (Q.coeff i)) hvs
      ⟨Q.coeff i, 1, w461152.w586498 hgm (hQb.2 i), w002415 m, ?_, ?_⟩
    · simp
    · simp [φ]
  have w432456 := w770658 hT E (G m) R x w221876 w795580 w639332 w000881
  refine w968506 ?_ w432456
  have h1 : 2 * G m + 2 ≤ G^[2] m := by
    have h := hG.w738684 (i := 1) (b := m) (x := G^[1] m + 2) (y := 2) le_rfl (by omega)
    rw [Function.iterate_one] at h
    nlinarith
  exact (hG.v073861 h1).trans (hG.w324033 (by norm_num) le_rfl)

end w387988.w430892.w642734
