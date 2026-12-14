import P.M95651
import P.M29167

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w491325 (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ w206100 F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F)) :
    ∃ α β : Fin d → WittVector p (w080701.w702044 p),
      MvPolynomial.map (Int.castRingHom (WittVector p (w080701.w702044 p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (w080701.w702044 p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (w080701.w702044 p) →+* w080701.w702044 p).comp
      (Int.castRingHom (WittVector p (w080701.w702044 p))) = Int.castRingHom (w080701.w702044 p) :=
    RingHom.ext_int _ _
  have hc : (w738292 ℤ F).coeff d = w206100 F 1 0 := by
    rw [w662543 hF le_rfl, w206100, w428813 hF]
    simp
  have hunit : Int.castRingHom (w080701.w702044 p) (w206100 F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (w080701.w702044 p) p]
    exact hp
  obtain ⟨w331580, w502070⟩ : ∃ g : Polynomial (w080701.w702044 p), g = (w738292 ℤ F).map
      (Int.castRingHom (w080701.w702044 p)) :=
    ⟨_, rfl⟩
  have w612022 : (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F).IsHomogeneous d := hF.map _
  have w715245 : w738292 (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F) =
      w331580 := by
    rw [w028091, w502070]
  have w046466 : Squarefree w331580 := by rw [← w715245]; exact w175216 w612022 hsq
  have w803030 : w331580.coeff d ≠ 0 := by rw [w502070, Polynomial.coeff_map, hc]; exact hunit
  have w695094 : w331580.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← w715245]; exact w051364 w612022) w803030
  have hsep : w331580.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr w046466
    | exact (PerfectField.separable_iff_squarefree (f := w331580)).2 w046466
  have hnd : w331580.roots.Nodup := Polynomial.nodup_roots hsep
  have w947929 : w331580 ≠ 0 := fun h => w803030 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card w331580.roots = d := by
    rw [← w695094]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits w331580)
    | exact (Polynomial.w154853 (IsAlgClosed.splits w331580)).symm
  have w560680 : w331580.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, w350856⟩ : ∃ r : Fin d → w080701.w702044 p,
      r = fun i => ((w331580.roots.toFinset.equivFinOfCardEq w560680).symm i : w080701.w702044 p) := ⟨_, rfl⟩
  have w651455 : Function.Injective r := by
    intro i j h
    rw [w350856] at h
    exact (w331580.roots.toFinset.equivFinOfCardEq w560680).symm.injective (Subtype.ext h)
  have w674989 : ∀ i, w331580.IsRoot (r i) := by
    intro i
    have hm := ((w331580.roots.toFinset.equivFinOfCardEq w560680).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots w947929] at hm
    rw [w350856]
    exact hm
  have w652703 : ∀ i, w331580.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (w674989 i)
  obtain ⟨w213160, w984060⟩ : ∃ g : Polynomial (WittVector p (w080701.w702044 p)),
      g = (w738292 ℤ F).map (Int.castRingHom (WittVector p (w080701.w702044 p))) := ⟨_, rfl⟩
  have w679104 : w213160.map WittVector.constantCoeff = w331580 := by
    rw [w984060, Polynomial.map_map, hφc, w502070]
  have w673740 : w213160.coeff d = Int.castRingHom (WittVector p (w080701.w702044 p)) (w206100 F 1 0) := by
    rw [w984060, Polynomial.coeff_map, hc]
  have w605111 : (w213160.coeff d).coeff 0 = Int.castRingHom (w080701.w702044 p) (w206100 F 1 0) := by
    rw [w673740, ← hφ, ← RingHom.comp_apply, hφc]
  have w582601 : IsUnit (w213160.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := w080701.w702044 p) _ ?_
    rw [w605111]
    exact hunit
  have w862310 : w213160.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [w984060]; exact Polynomial.natDegree_map_le.trans (w051364 hF))
          w582601.ne_zero
  have w063960 : w213160.leadingCoeff = w213160.coeff d := by rw [Polynomial.leadingCoeff, w862310]
  have hlift : ∀ i, ∃ ρ : WittVector p (w080701.w702044 p), w213160.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine w665081.w673075 p w213160 (by rw [w063960]; exact w582601)
        (r i) ?_ ?_
    · rw [w679104]; exact w674989 i
    · rw [w679104]; exact w652703 i
  choose ρ hρ hρr using hlift
  have w461186 : Function.Injective ρ := fun i j h => w651455 (by rw [← hρr i, ← hρr j, h])
  have w458868 : w213160 ≠ 0 := fun h => w582601.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ w213160.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map w461186)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots w458868).mpr (hρ i)
  have w165528 : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : w213160.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [w165528, ← w862310]
    exact Polynomial.card_roots' w213160
  have w618006 : w213160 = Polynomial.C (w213160.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := w213160)
        (by rw [hroots, w165528, w862310])
    rw [hroots, Multiset.map_map, w063960] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (w080701.w702044 p),
      α = fun i => if i = ⟨0, hd⟩ then w213160.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = w213160.coeff d := by rw [hα]; exact if_pos hi
      rw [e, w605111]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have w316103 : ∏ i, α i = w213160.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have w745081 : ∀ i, w738292 (WittVector p (w080701.w702044 p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [w738292, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine w263773 (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (w080701.w702044 p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [w028091, ← w984060, map_prod]
      simp only [w745081]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, w316103]
      exact w618006
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (w651455.ne hij))

end w403962.w926509
