import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w828728

open w439130.V.w052580

variable {K : Type} [Field K] [Algebra ℂ K] {X : v827334 ℂ K} {P : Fin (X.M + 1) → ℂ}
  {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.w667821 b)} {ev : v807956 q →ₐ[ℂ] ℂ}

theorem w315752 (w000881 : ∀ r v, w271602 X r P v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v) {r : K}
    {u v : ℂ} (hu : w271602 X r P u) (w573381 : w271602 X r P v) : u = v := by
  obtain ⟨h1, rfl⟩ := (w000881 _ _).1 hu
  obtain ⟨h2, rfl⟩ := (w000881 _ _).1 w573381
  rfl

theorem v939105 (w000881 : ∀ r v, w271602 X r P v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : w271602 X r P u) (hs : w271602 X s P v) : w271602 X (r * s) P (u * v) := by
  obtain ⟨hr', rfl⟩ := (w000881 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (w000881 _ _).1 hs
  exact (w000881 _ _).2 ⟨mul_mem hr' hs', by rw [← map_mul]; rfl⟩

theorem v854966 (w000881 : ∀ r v, w271602 X r P v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v) {r s : K}
    {u v : ℂ} (hr : w271602 X r P u) (hs : w271602 X s P v) : w271602 X (r + s) P (u + v) := by
  obtain ⟨hr', rfl⟩ := (w000881 _ _).1 hr
  obtain ⟨hs', rfl⟩ := (w000881 _ _).1 hs
  exact (w000881 _ _).2 ⟨add_mem hr' hs', by rw [← map_add]; rfl⟩

theorem w427006 (w000881 : ∀ r v, w271602 X r P v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, w271602 X (r i) P (v i)) :
    w271602 X (∏ i ∈ s, r i) P (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (w000881 _ _).2 ⟨one_mem _, by convert map_one ev⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact v939105 w000881 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem v082918 (w000881 : ∀ r v, w271602 X r P v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v) {ι : Type}
    (s : Finset ι) (r : ι → K) (v : ι → ℂ) (h : ∀ i ∈ s, w271602 X (r i) P (v i)) :
    w271602 X (∑ i ∈ s, r i) P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (w000881 _ _).2 ⟨zero_mem _, by convert map_zero ev⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact v854966 w000881 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end w828728

theorem w828728 : w507169 := by
  intro hPi w403742 w634210 K _ _ X p t b D z U W ψ c y h g hC hg w hw hh hw0
  obtain ⟨hP, hb1, -⟩ := hC.point w hw
  obtain ⟨q, ev, -, w000881⟩ := w403742 ℂ K X (ψ w) b hP (by rw [hb1]; exact one_ne_zero)
  have w197245 : ∀ l, w271602 X (D l (w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i)) (ψ w)
      (fderiv ℂ (g l) w (Pi.single l 1)) := fun l =>
    (w634210 K X (p + 1) b D z U W ψ U _ (g l) hC hC.isOpen.1 subset_rfl (hg l)).2 w hw l
  have hz : ∀ i, w271602 X (z i) (ψ w) (w i) := hC.value w hw
  have hsum := w828728.v082918 w000881 Finset.univ
    (fun l => z l * D l (w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    (fun l => w l * fderiv ℂ (g l) w (Pi.single l 1))
    fun l _ => w828728.v939105 w000881 (hz l) (w197245 l)
  have w728137 := w828728.v939105 w000881
    (w828728.w427006 w000881 Finset.univ z w fun i _ => hz i) hh
  have w441061 : ∀ l, D l (∏ i ∈ Finset.univ.erase l, z i) = 0 := by
    intro l
    refine Finset.prod_induction _ (fun x => D l x = 0) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [Derivation.leibniz, ha, ha', smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro i hi
      rw [hC.dual.1 l i]
      simp [(Finset.ne_of_mem_erase hi).symm]
  have w759487 : ∑ l, z l * D l (w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) =
      (∏ i, z i) * v466245 D c y := by
    rw [← hPi ℂ K p t D z c y hC.dual, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, w441061 l, smul_zero, zero_add, smul_eq_mul,
      ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ l)]
    ring
  rw [w759487] at hsum
  have w214820 := w828728.w315752 w000881 hsum w728137
  have w713276 : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
  have key : ∀ l, fderiv ℂ (g l) w (Pi.single l 1) / v926624 l w =
      w l * fderiv ℂ (g l) w (Pi.single l 1) / ∏ i, w i := by
    intro l
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ l), v926624]
    have h1 := hw0 l
    have h2 : ∏ i ∈ Finset.univ.erase l, w i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hw0 i
    field_simp
  rw [Finset.sum_congr rfl fun l _ => key l, ← Finset.sum_div, w214820, mul_div_cancel_left₀ _ w713276]

end w439130.w691679
