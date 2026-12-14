import P.M81361
import P.M87860

open w403962.w732699
namespace w595962.w325710

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M D t : ℕ} {ζ : R} {d : Fin g → Fin g →
    Fin (t + 1)}
  (μ : Fin D → v892385 (Fin g) M)

theorem w746977 (φ : R →+* S) : φ (w098999 ζ d μ) = w098999 (φ ζ) d μ := by
  simp only [w098999, map_sum, map_pow]

theorem w787474 {i j : Fin g} (h : d i j ≠ d j i) : w098999 ζ d μ = 0 := by
  refine sum_eq_zero fun v w573381 => (h (Fin.ext ?_)).elim
  obtain ⟨-, -, w573381⟩ := mem_filter.1 w573381
  rw [← w573381 i j, ← w573381 j i]
  simp only [add_comm]

private noncomputable def v495401 (v : Fin g → ℤ) : Sym2 (Fin g) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by
    simp only [add_comm]⟩)

private theorem w815599 (v : Fin g → ℤ) (i j : Fin g) :
    v495401 v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

private theorem w629001 {m m' : Sym2 (Fin g) →₀ ℕ} :
    m = m' ↔ ∀ i j, m s(i, j) = m' s(i, j) :=
  ⟨fun h _ _ => h ▸ rfl, fun h => Finsupp.ext (Sym2.ind h)⟩

private def box (t : ℕ) (b : v892385 (Fin g) M) : Finset (Fin g → ℤ) :=
  {v ∈ Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t | ∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)}

private theorem w936284 {x : ℤ} {t : ℕ} (h : (x + x).natAbs ^ 2 ≤ t) :
    x ∈ Icc (-t : ℤ) t := by
  have := (Nat.le_self_pow two_ne_zero _).trans h
  rw [mem_Icc]
  omega

private theorem w414951 (η : R) (b : v892385 (Fin g) M) {m : Sym2 (Fin g) →₀ ℕ}
    (hm : ∀ i, m s(i, i) ≤ t) :
    MvPowerSeries.coeff m (w270997 M η b) = MvPowerSeries.coeff m
      (∑ v ∈ box t b,
        MvPowerSeries.monomial (v495401 v) (η ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat)) := by
  classical
  simp only [map_sum, MvPowerSeries.coeff_monomial, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [box, mem_filter, Fintype.mem_piFinset, w629001, w815599]
  exact ⟨fun h => ⟨⟨fun i => w936284 (h.2.2 i i ▸ hm i), h.2.1⟩, h.2.2⟩,
    fun h => ⟨fun i => w936284 (h.2 i i ▸ Finsupp.le_degree _ m), h.1.2, h.2⟩⟩

private theorem w349057 {ι : Type} {η : R} {N : ℕ} (hN : N ≠ 0) (hη : η ^ N = 1)
    (s : Finset ι)
    (a : ι → ℤ) : ∏ j ∈ s, η ^ (a j % N).toNat = η ^ ((∑ j ∈ s, a j) % N).toNat := by
  have h0 : ∀ x : ℤ, ((x % N).toNat : ℤ) = x % N := fun x =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hN))
  rw [prod_pow_eq_pow_sum]
  refine pow_eq_pow_of_modEq (Int.natCast_modEq_iff.1 ?_) hη
  rw [Nat.cast_sum, h0, Int.ModEq, Int.emod_emod, sum_int_mod s N a]
  simp only [h0]

theorem w987101 (hM : M ≠ 0) (hζ : ζ ^ (2 * M ^ 2) = 1) {n : Sym2 (Fin g) →₀ ℕ}
    (h : ∀ i j, n s(i, j) = d i j) :
    w098999 ζ d μ = MvPowerSeries.coeff n (∏ j, w270997 M (ζ ^ 2) (μ j)) := by
  classical
  have finite :
    MvPowerSeries.coeff n (∏ j, w270997 M (ζ ^ 2) (μ j)) = MvPowerSeries.coeff n (∏ j,
    ∑ v ∈ box t (μ j),
      MvPowerSeries.monomial (v495401 v) ((ζ ^ 2) ^ ((∑ i,
        v i * ((μ j).2 i : ℕ)) % M ^ 2).toNat)) := by
    rw [MvPowerSeries.coeff_prod, MvPowerSeries.coeff_prod]
    refine sum_congr rfl fun l hl => prod_congr rfl fun j _ => w414951 _ _ fun i => ?_
    have : l j ≤ n := (mem_finsuppAntidiag.1 hl).1 ▸ single_le_sum (fun _ _ => zero_le) (mem_univ j)
    exact (this _).trans ((h i i).trans_le (Nat.lt_succ_iff.1 (d i i).2))
  rw [finite, prod_univ_sum]
  simp only [map_sum, MvPowerSeries.prod_monomial, MvPowerSeries.coeff_monomial, ← sum_filter]
  refine sum_congr ?_ fun v _ => ?_
  · ext v
    simp only [box, mem_filter, Fintype.mem_piFinset, w629001, w815599, h,
      w881019,
      Finsupp.finsetSum_apply, forall_and, and_assoc, eq_comm]
  · rw [← Nat.cast_pow, w349057 (pow_ne_zero 2 hM) ((pow_mul ζ 2 _).symm.trans hζ),
      ← pow_mul]
    rfl

end w595962.w325710
