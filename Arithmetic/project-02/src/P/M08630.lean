import P.M31198
import P.M97362

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.w911996.w499217
open v476208

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : w569116 O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem w258262 (cells : v174840) (w290733 : v878938) (hg : 0 < g) (hD : D.v225906)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ w371391 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      w707149 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, w417284, hG⟩ := w290733 L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have w428092 : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have w686387 : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have w731079 : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [w686387, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have w418967 : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := w731079 c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, w686387]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have w515693 : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, w515693⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, w515693⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := w418967 ⟨c, w515693⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (w417284 h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set w989465 : A := ⟨y₀.map O.subtype, w428092 y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * w989465 := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, w686387, HahnSeries.C_mul_eq_smul]
    have w961853 : V.valuation (ι w989465) = 1 := by
      have w660186 : ι w989465 ∈ V := (hG w989465).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG w989465).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr w660186) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (w417284 h).mpr hlt)
    rw [hsplit, map_mul, map_mul, w961853, mul_one]
    by_contra hlt
    push Not at hlt
    have w278159 : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := w418967 ⟨a, w278159⟩
    have hz : red h = 0 := (w417284 h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, w278159⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, w278159⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have w639332 : (⟨a, w278159⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, w639332, by rw [mul_comm]; exact w639332⟩, rfl⟩
  let w756387 : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have w359842 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((w756387 j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [w756387]
    split_ifs
    rfl
  have w112245 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (w756387 j)) := fun j hj =>
    hM (w756387 j) (-(j : ℤ)) (by rw [w359842 j hj]; exact (hY j hj).2.1)
  have w107972 : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (w756387 (j + 1))) ^ j = V.valuation (ι (w756387 j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨w110581, w246939⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨w110581, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, w740289⟩ := hF j ⟨w110581, w246939⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have w671926 : MvPolynomial.aeval ![w756387 j, w756387 (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![w756387 j, w756387 (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have w990265 : (fun i => ((![w756387 j, w756387 (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact w359842 j hj0
        · exact w359842 (j + 1) hj1
      rw [w990265]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (w756387 j), ι (w756387 (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![w756387 j, w756387 (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, w671926, map_zero] at e
      have w719332 : (⇑ι ∘ ![w756387 j, w756387 (j + 1)]) = ![ι (w756387 j), ι (w756387 (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [w719332] at e
      exact e.symm
    refine w893334.w079278 V.valuation (by omega) (by omega) (ι (w756387 j)) (ι (w756387 (j + 1)))
      (w112245 j hj0) (w112245 (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
    · have hm' : m ∈ H.support := MvPolynomial.support_map_subset φ H hm
      have hw := hwt m hm'
      have h1 : m ≠ Finsupp.single 1 j := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (j + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : H.coeff m = (F j).coeff m := by
        have h2' : ¬(Finsupp.single 0 j + Finsupp.single 0 1 = m) := by
          rw [← Finsupp.single_add]; exact Ne.symm h2
        simp [hH, MvPolynomial.coeff_X_pow, Ne.symm h1, h2']
      rw [MvPolynomial.coeff_map, hc]
      exact hK1 _ (w740289 m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  have w313712 : ∀ t ≤ 2 * g + 1, V.valuation (ι (w756387 (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (w756387 (2 * g))).1.mpr ?_)) (w112245 _ hj)
      intro n; rw [w359842 _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := w107972 (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (w756387 (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨w110581, w246939⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have w573381 := w313712 (j - 2 * g) (by omega)
  rw [← e] at w573381
  have w660186 : ι (w756387 j) ∈ V := (V.valuation_le_one_iff _).mp w573381.le
  have := (hG (w756387 j)).1.mp w660186 n
  rwa [w359842 j ⟨w110581, w246939⟩] at this

end w439130.w705092.w541206.w911996.w499217
