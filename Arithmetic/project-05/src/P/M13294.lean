module
public import P.M08333

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Matrix MeasureTheory Finset

private theorem w964967 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) =
      ENNReal.ofReal (|G.det|⁻¹ * ∏ p, (2 * ρ p)) := by
  have w557112 : LinearMap.det (Matrix.toLin' G) = G.det := LinearMap.det_toLin' G
  rw [Measure.addHaar_preimage_linearMap _ (by rwa [w557112]), Real.volume_pi_Ioo, w557112]
  have h2 : ∀ p, ρ p - -ρ p = 2 * ρ p := fun p => by ring
  simp only [h2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by linarith [hρ p]),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]

theorem w497395 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(G *ᵥ y) p| < ρ p) → y = 0) :
    ∏ p, ρ p ≤ |G.det| * ZLattice.covolume L := by
  classical
  by_contra hlt
  push_neg at hlt
  set s : Set (ι → ℝ) := Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have w350140 : 0 < |G.det| := abs_pos.mpr hG
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hF
  have w549770 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have w599514 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) := by
    rw [hcov, measureReal_def, ENNReal.ofReal_toReal w549770]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' G)
  have w933151 := ZLattice.covolume_pos L volume
  have w501449 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, w964967 G hG ρ hρ, w599514, Module.finrank_fintype_fun_eq_card,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul w933151.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 w350140) (prod_pos fun p _ => by linarith [hρ p])),
      prod_mul_distrib, prod_const, card_univ]
    have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have h3 : ZLattice.covolume L < |G.det|⁻¹ * ∏ p, ρ p := by
      rw [lt_inv_mul_iff₀ w350140]
      exact hlt
    calc ZLattice.covolume L * 2 ^ Fintype.card ι < (|G.det|⁻¹ * ∏ p, ρ p) * 2 ^ Fintype.card ι :=
          mul_lt_mul_of_pos_right h3 h2
      _ = |G.det|⁻¹ * (2 ^ Fintype.card ι * ∏ p, ρ p) := by ring
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv w501449
  apply hx0
  have w046396 : ∀ p, |(G *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 w046396)

end w439130.v447140.v804606
