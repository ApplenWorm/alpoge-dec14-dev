import P.M31198

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.w911996
open v476208

variable {R : Type} [CommRing R] {g : ℕ}

private lemma w569116.w644832.v633342 {C C' C'' : w569116 R g} {μ : Rˣ} (h' : C.w644832 μ C')
    (h'' : C.w644832 μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨w988809, w120835⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := w120835 j (n + j)
    simp only [w569116.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' w988809
  subst hf
  rw [hg', w988809]

private lemma w569116.v463352.w402246 (cells : v174840) {C D : w569116 R g} (hC : C.v225906) (hD : D.v225906)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.v463352 D μ Φ) (hd : C.w184541 fun _ : Unit => (1 : R)) :
    D.w184541 fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', w763155, hcomm⟩ := (((cells.w930249.w700253 R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have w752827 := ((cells.w930249.w814691 R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso w763155 hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← w752827.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma w569116.v708928 {R' R'' : Type} [CommRing R'] [CommRing R''] (C : w569116 R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w569116.map, w569116.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma w569116.w157550 (cells : v174840) {C : w569116 R g} (hg : 0 < g) (hC : C.v225906)
    (hd : C.w184541 fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).w839332 := by
  intro w373821
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have w573381 : (C.map ρ).v225906 := ((cells.w930249.w814691 R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).v225906 :=
    ((cells.w930249.w814691 R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have w220838 : (C.map (ι.comp ρ)).w839332 := by
    rw [← w569116.v708928]
    exact (cells.w634955 L g (C.map ρ) hg w573381).2.2.2 _ ι w373821
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.w634955 _ g _ hg hv').1 w220838 hic

private lemma w569116.w869807.v563462 (cells : v174840) {C D C' D' : w569116 R g} (hC : C.v225906) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.w644832 μ C') (hD' : D.w644832 μ D')
    (hs : C.w869807 S b D) : ∃ b', C'.w869807 S b' D' := by
  obtain ⟨⟨w055743, w675665, w868476, Φ, hiso, w044520⟩, hN, w083319⟩ := hs
  obtain ⟨C₁, w205792, -, hC₁, w184909, w140745, -, -, -⟩ := (cells.w930249.w814691 R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, w239340, w360415, w731726, w406057, w469143, w620280, w393929, -⟩ :=
    (cells.w930249.w814691 R g D w675665).2.2.2.2.1 μ
  obtain rfl := w569116.w644832.v633342 hC' hC₁
  obtain rfl := w569116.w644832.v633342 hD' w731726
  have w947525 := cells.w930249.w700253 R
  have hsymm := ((w947525.2 μ).2 w205792 w184909.1).1
  have h1 := ((w947525.2 1).2 Φ hiso.1).2.1 μ w239340 w406057.1
  have h2 := ((w947525.2 μ⁻¹).2 w205792.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have w387345 : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • w205792 (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [w569116.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, w140745, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have w641080 : C'.v688623 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • w205792 (C.v688623 b) := by
    simp only [w569116.v688623, hf, map_add, map_sum, w387345, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, w360415, ?_, w205792.symm.trans (Φ.trans w239340), ⟨h2, ?_⟩, ?_⟩, w393929 hN, ?_⟩⟩
  · simp [w055743 h (hC'.1 ▸ hh)]
  · rw [hD'.1, w868476]
  · rw [← w406057.2, ← hiso.2, ← w184909.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [w641080, AlgEquiv.trans_apply, AlgEquiv.trans_apply, w387345, AlgEquiv.symm_apply_apply,
      w387345, w044520, w387345]
    ext n
    rw [HahnSeries.coeff_smul, w469143, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [w620280]
    exact w083319

theorem w124769 : w654139 := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => w569116.w869807.v563462 cells hC hC' hD' hs,
    fun _ _ hD hiso hd => w569116.v463352.w402246 cells hC hD hiso hd,
    fun hd L _ ρ => w569116.w157550 cells hg hC hd L ρ⟩

end w439130.w705092.w541206.w911996
