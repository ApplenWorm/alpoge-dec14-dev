module
public import P.M61046
public import P.M47320
public import P.M41177
public import P.M10674

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876.w439725
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w365845

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) {ξ : w672285 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem w616614 {P : OnePoint (w702044 p) → Prop}
    (h : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → P ((s : w702044 p) : OnePoint (w702044 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p))} :
    Set (OnePoint (w702044 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem w627863 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam)
    (hξ : w092834 S U lam m ξ)
    (hX : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) (hc : w228431 (m + 1) c)
    {η : w250134 p W.M} (hη : w752289 S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (w225003 hφ (X := X) r).w746031 w) :
    w530770 (w628217.w220534 _ w) η = w530770 w (w229661 (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (w702044 p)ˣ), w287216 ((w225003 hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine w357961.w560388.w963078 fun a => ?_
    rw [← map_inv, w816164.w808315]
    exact w816164.w522434 (hw a) _
  have w487424 : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 →
      w530770 w (η.v892529 ((s : w702044 p) : OnePoint (w702044 p))) = w530770 w (w229661 (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := w799971 S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => w225675 w * (|c'| / (p : ℝ) ^ D * √(w357961.v296260 (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((w920300.w296662.w521680.w705962 p |c'|).mul_const
        (√(w357961.v296260 (W.M.Sub Unit)))).const_mul (w225675 w)
    have hle : |w530770 w (ξ (w223371 ι r) (w846005 r (WittVector.teichmuller p (s : w702044 p))) (v133105 (m + 1) c)) -
        w530770 w (w229661 (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := w920300.w296662.w521680.w192371 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : w530770 w (w229661 (U := U) (m := m) S ι c) =
          w530770 w (w287216 ((w225003 hφ (X := X) r).tor p D (w717125 D s))⁻¹ • w229661 (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (w717125 D s)]
        rw [w033884.w335579]
      rw [he]
      refine (w366186 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (w603083 _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have w000881 : ∀ᶠ s in cofinite, w530770 ((w628217.w220534 _ w : w250134 p W.M).v892529 s) (η.v892529 s) = w530770 w (w229661 (U := U) (m := m) S ι c) :=
    w616614 fun s hs => by rw [w628217.w714518]; exact w487424 s hs
  exact tendsto_nhds_unique (w628217.w784594 (w628217.w220534 _ w) η)
    (tendsto_const_nhds.congr' (w000881.mono fun s h => h.symm))

end w920300.w047857.w644876.w439725
