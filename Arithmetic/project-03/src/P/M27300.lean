module
public import P.M53249
public import P.M57812
public import P.M52652

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

variable {sp : v921748 k L → v921748 w091031 w084172} {z : L}

theorem w300617.w801946 (w217862 : R.w300617 sp) (h : R.v407544) (hz : R.v967289 z) :
    w963748 w091031 (R.v711957 z) = (w963748 k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.w584032
  refine w819055 (fun Q => ?_) ?_
  swap
  · rw [v358790, (w408814 hzs).1, (w408814 hzb).1, h.w858492]
  obtain ⟨x, hx⟩ := h.w500693
  obtain ⟨t, ht, w717004⟩ : ∃ t, R.w595652 t ∧ Q.1 (R.v711957 t) ≤ 1 := by
    rcases le_total (Q.1 (R.v711957 x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.v308409, ?_⟩
      rw [w842133, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := w141631 ht.transcendental w717004
  obtain ⟨m₁, hm₁⟩ := ht.w303769 h.w858492
  obtain ⟨b, hbL, w055743, w959584, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, w073567, w437021, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : w385141 k L) ≤ m • (w269440 k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := w217862 _ _ (w382563 hzs hE w073567)
  rw [hz.w935466 a w437021, hab] at hd
  obtain ⟨w579870, w049608⟩ := w559259 hzb w959584
  have hQ := (w904456 w579870).1 hd Q
  rw [w049608] at hQ
  have w937357 : ((2 • m • (w269440 k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← w217862.w769842 ht]
    simp [(w354703).2 w717004]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, w937357, add_zero] at hQ
  linarith

theorem w300617.w805037 (w217862 : R.w300617 sp) (h : R.v407544) (hz : R.v967289 z)
    (n : ℕ) : w943667 w091031 (R.v711957 z) n = w169090 (((n : ℤ) • w963748 k z).mapDomain sp) := by
  rw [w943667, w217862.w801946 h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem w462582 (hz : w903725 k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ w236986 k L) :
    2 * (w236986 k L : ℤ) ≤ ((n : ℤ) • w963748 k z).degree := by
  rw [map_zsmul, (w408814 hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ w236986 k L := by exact_mod_cast hg
  nlinarith

theorem w300617.w075264 (w217862 : R.w300617 sp) (h : R.v407544) (hz : R.v967289 z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ w236986 k L) :
    R.w389292 (w943667 k z n) = w943667 w091031 (R.v711957 z) n := by
  rw [w943667, w217862.w360570 h ((w462582 hz.isSeparating hn hg).trans' (by omega)),
    ← w217862.w805037 h hz n, w943667]

end v760493

end w439130.w250134
