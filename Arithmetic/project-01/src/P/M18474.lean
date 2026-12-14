module
public import P.M92768
public import P.M67817
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Matrix Fintype
open scoped Nat

theorem w733885 {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (w110843 Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem w822581 {G : ℕ → ℕ} (hG : w767388 G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.w016201 1 g
  have w704652 : β ≤ G^[1] g := by simpa using hβ
  have w261492 : 1 ≤ G^[1] g := by have := hG.v269580 g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.v707039 w704652 g1
  have w113818 : β + 1 ≤ G^[2] g := hG.v707039 w704652 w261492
  have w624511 : β + g + 1 ≤ G^[3] g := hG.v707039 s2 (hG.up w261492 (by norm_num))
  have w182631 : (β + g + 1) ^ n ≤ G^[4] g := hG.v049081 w624511 (hG.up (hn.trans g1) (by norm_num))
  have w862949 : (β + 1) ^ n ≤ G^[4] g := hG.v049081 (hG.up w113818 (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have w141886 : a * (β + g + 1) ^ n ≤ G^[5] g := hG.v904578 (hG.up (ha.trans g1) (by norm_num)) w182631
  have w998768 : b * (β + 1) ^ n ≤ G^[5] g := hG.v904578 (hG.up (hb.trans g1) (by norm_num)) w862949
  have t2 : 2 ^ g ≤ G^[2] g := hG.w089393 g1
  have w823203 : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.v904578 t2 t2
  have w506625 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.v904578 w141886 (hG.up w823203 (by norm_num))
  have w269864 : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.v707039 w506625 (hG.up w261492 (by
      norm_num))
  have w930921 : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.v707039 w998768 (hG.up w261492 (by norm_num))
  have w735868 : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.v435866 w930921
  have w921354 := hG.v049081 w269864 (hG.up w930921 (by norm_num : 6 ≤ 7))
  have w290916 := hG.v904578 (hG.up w735868 (by norm_num : 7 ≤ 8)) w921354
  have nβ : n * β ≤ G^[2] g := hG.v904578 (hn.trans g1) w704652
  have w122305 := hG.v707039 w290916 (hG.up nβ (by norm_num : 2 ≤ 9))
  have w023800 := hG.v707039 w122305 (hG.up w862949 (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.v707039 (hn.trans g1) (hb.trans g1)
  exact ⟨hG.v707039 (hG.up N2 (by norm_num)) w998768, w290916, w023800⟩

theorem w963021 : w350664 := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, w914168⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := w565234 n g with w499597
  have hβ : β ≤ G g := hD n g (by omega)
  have w795580 : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (w914168 m i).1
  obtain ⟨d, v, w579870, w484462, w213830, w933533, w477261⟩ :=
    w018898.w453376 (v695077.v139867 A β (β + g)) (H := 2 ^ g)
      (fun p q => v695077.w748090 w914168 p q)
  obtain ⟨hS1, hS2, w578794⟩ := w822581 hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : w018898.bound (μ × v695077.w002308 σ (β + g)) (ι × v695077.w002308 σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [w018898.bound, Fintype.card_prod, Fintype.card_coe, v695077.w244493, hK]
    push_cast
    ring
  rw [hbound] at w484462 w213830
  have w118537 : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact w213830 j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × v695077.w002308 σ β)
  refine ⟨card (ι × v695077.w002308 σ β), Matrix.of fun i k => v695077.v324270 β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, v695077.w244493]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (w951798 σ σ _ _ _ 0).1 (hL.le w578794 (by norm_num)) (v695077.w317014 _ (w118537 _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (v695077.w936671 w795580 (w933533 (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have w382075 : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact w484462
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have w909518 : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr w579870) w382075)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have w050337 := hH g Λ σ μ ι (A.map (w110843 Λ)) (by omega)
      (fun m i => (w733885 (A m i)).trans (w795580 m i))
    have hx' := w050337.1 x hx
    set B : Matrix ι (Fin (card (ι × v695077.w002308 σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => v695077.v324270 β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (w110843 Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ w565234 (card σ) g} ≤
        LinearMap.range (B.map (w110843 Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, w590547⟩
      obtain ⟨a, ha⟩ := w477261 Λ w909518 (v695077.w029893 β y)
        (by simpa using v695077.w415162 w590547 hy0 (β + g))
      have w754174 : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • v695077.v324270 β (fun q => (v j q : Λ)) :=
          by
        rw [← v695077.w654295, ← ha, v695077.w154515 w590547]
      rw [SetLike.mem_coe, w754174]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, v695077.w028034]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end w439130.w364882
