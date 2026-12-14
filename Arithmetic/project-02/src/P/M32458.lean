import P.M31198
import P.M97362
import P.M08630
import P.M82349
import P.M00027
import P.M98008
import P.M83480
import P.M84792
import P.M12616

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.w911996.w985002
open v476208

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : w569116 O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

set_option maxHeartbeats 800000 in
theorem w705455 (cells : v174840) (w518406 : w332347) (w290733 : v878938) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.v225906)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ w371391 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      w707149 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ n, (Y (2 * g)).coeff n ∈ O := by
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
  by_contra hnot
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have w440167 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hLK : ∀ c : L, algebraMap L (FractionRing A) c = ι (algebraMap L A c) := fun c =>
    IsScalarTower.algebraMap_apply L A (FractionRing A) c
  have w906596 : 1 < V.valuation (ι (w756387 (2 * g))) := by
    by_contra hle
    push Not at hle
    refine hnot fun n => ?_
    have := (hG _).1.mp ((V.valuation_le_one_iff _).mp hle) n
    rwa [w359842 _ h2g] at this
  have w813154 : V.valuation (ι (w756387 (2 * g + 1))) ^ (2 * g) = V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1) :=
    w107972 (2 * g) ⟨le_rfl, by omega⟩
  obtain ⟨G, w391614, w576019⟩ : ∃ G : MvPolynomial (Fin 2) L, (∀ m ∈ G.support,
      m 0 * (2 * g) + m 1 * (2 * g + 1) < 2 * g * (2 * g + 1) ∧
        V.valuation (algebraMap L (FractionRing A) (G.coeff m)) < 1) ∧
      ι (w756387 (2 * g + 1)) ^ (2 * g) - ι (w756387 (2 * g)) ^ (2 * g + 1) +
        MvPolynomial.eval ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) = 0 := by
    obtain ⟨⟨hrel, hwt⟩, -, w740289⟩ := hF (2 * g) ⟨le_rfl, by omega⟩
    refine ⟨F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1), fun m hm => ?_, ?_⟩
    · have hw := hwt m hm
      have h1 : m ≠ Finsupp.single 1 (2 * g) := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (2 * g + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : (F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1)).coeff m =
          (F (2 * g)).coeff m := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow,
          if_neg (Ne.symm h1), if_neg (Ne.symm h2), sub_zero, add_zero]
      rw [hc, hLK]
      exact hK1 _ (w740289 m h1 h2)
    · have w671926 : MvPolynomial.aeval ![w756387 (2 * g), w756387 (2 * g + 1)] (F (2 * g)) = 0 := by
        apply Subtype.ext
        have e := MvPolynomial.comp_aeval_apply ![w756387 (2 * g), w756387 (2 * g + 1)] A.val (F (2 * g))
        rw [Subalgebra.coe_val] at e
        rw [e, ZeroMemClass.coe_zero]
        have w990265 : (fun i => ((![w756387 (2 * g), w756387 (2 * g + 1)] i : A) : L⸨X⸩)) = ![Y (2 * g), Y (2 * g + 1)] := by
          funext i
          fin_cases i
          · exact w359842 _ h2g
          · exact w359842 _ w440167
        rw [w990265]
        exact hrel
      have hK0 : MvPolynomial.eval₂ (algebraMap L (FractionRing A)) ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))]
          (F (2 * g)) = 0 := by
        have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![w756387 (2 * g), w756387 (2 * g + 1)] (F (2 * g))
        rw [← MvPolynomial.aeval_def, w671926, map_zero] at e
        have w719332 : (⇑ι ∘ ![w756387 (2 * g), w756387 (2 * g + 1)]) = ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))] := by
          funext i
          fin_cases i <;> rfl
        rw [w719332, ← IsScalarTower.algebraMap_eq] at e
        exact e.symm
      rw [MvPolynomial.eval_map]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  obtain ⟨w, hw0, hwv, hwz⟩ : ∃ w : L, w ≠ 0 ∧
      V.valuation (algebraMap L (FractionRing A) w) = V.valuation (ι (w756387 (2 * g + 1))) ∧
      V.valuation (ι (w756387 (2 * g + 1)) / algebraMap L (FractionRing A) w - 1) < 1 := by
    have w713276 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), w756387 j ≠ 0 := fun j hj h => by
      have e := (hY j hj).2.1
      rw [← w359842 j hj, h] at e
      simp at e
    have hv1 : ∀ u : V, red u ≠ 0 → V.valuation (u : FractionRing A) = 1 := fun u hu =>
      le_antisymm ((V.valuation_le_one_iff _).mpr u.2) (not_lt.mp fun hlt => hu ((w417284 u).mpr hlt))
    have hsplit : ∀ (s : A) (a : L) (W : O⸨X⸩) (hW : W ∈ D.ring), (s : L⸨X⸩) = a • W.map O.subtype →
        s = algebraMap L A a * ⟨_, w428092 W hW⟩ := fun s a W hW h => Subtype.ext (by
      change (s : L⸨X⸩) = algebraMap L L⸨X⸩ a * W.map O.subtype
      rw [h, w686387, HahnSeries.C_mul_eq_smul])
    obtain ⟨a, Y₀, w896554, w673805, hya⟩ := (hG _).2.2 (w713276 _ h2g)
    obtain ⟨b, Z₀, w901225, w393373, hzb⟩ := (hG _).2.2 (w713276 _ w440167)
    obtain ⟨w491099, hyh, hyr⟩ := (hG ⟨_, w428092 _ w896554⟩).2.1 Y₀ w896554 rfl
    obtain ⟨w011396, w355847, hzr⟩ := (hG ⟨_, w428092 _ w901225⟩).2.1 Z₀ w901225 rfl
    have w407428 : V.valuation (w491099 : FractionRing A) = 1 := hv1 w491099 (by rw [hyr]; exact w673805)
    have w431169 : V.valuation (w011396 : FractionRing A) = 1 := hv1 w011396 (by rw [hzr]; exact w393373)
    have w336925 : ι (w756387 (2 * g)) = algebraMap L (FractionRing A) a * w491099 := by
      rw [hsplit _ a Y₀ w896554 hya, map_mul, hLK, hyh]
    have hzs : ι (w756387 (2 * g + 1)) = algebraMap L (FractionRing A) b * w011396 := by
      rw [hsplit _ b Z₀ w901225 hzb, map_mul, hLK, w355847]
    have hva : V.valuation (ι (w756387 (2 * g))) = V.valuation (algebraMap L (FractionRing A) a) := by
      rw [w336925, map_mul, w407428, mul_one]
    have hvb : V.valuation (ι (w756387 (2 * g + 1))) = V.valuation (algebraMap L (FractionRing A) b) := by
      rw [hzs, map_mul, w431169, mul_one]
    have w505222 : 1 < V.valuation (algebraMap L (FractionRing A) a) := hva ▸ w906596
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at w505222
    have w598398 : V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one w906596))
    have hE : V.valuation (MvPolynomial.eval ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A)))) < V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1) := by
      rw [MvPolynomial.eval_eq']
      refine Valuation.map_sum_lt _ w598398 fun m hm => ?_
      have hm' : m ∈ G.support := MvPolynomial.support_map_subset _ G hm
      obtain ⟨hw, hc⟩ := w391614 m hm'
      rw [Fin.prod_univ_two, MvPolynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]
      have hle : V.valuation (ι (w756387 (2 * g))) ^ m 0 * V.valuation (ι (w756387 (2 * g + 1))) ^ m 1 ≤
          V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1) := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by omega : 2 * g ≠ 0)).mp ?_
        calc (V.valuation (ι (w756387 (2 * g))) ^ m 0 * V.valuation (ι (w756387 (2 * g + 1))) ^ m 1) ^ (2 * g)
            = V.valuation (ι (w756387 (2 * g))) ^ (m 0 * (2 * g)) *
                (V.valuation (ι (w756387 (2 * g + 1))) ^ (2 * g)) ^ m 1 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 1)]
          _ = V.valuation (ι (w756387 (2 * g))) ^ (m 0 * (2 * g) + m 1 * (2 * g + 1)) := by
              rw [w813154, ← pow_mul, ← pow_add, mul_comm (2 * g + 1)]
          _ ≤ V.valuation (ι (w756387 (2 * g))) ^ (2 * g * (2 * g + 1)) := pow_le_pow_right' w906596.le hw.le
          _ = (V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1)) ^ (2 * g) := by
              rw [← pow_mul, Nat.mul_comm (2 * g + 1) (2 * g)]
      calc V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            (V.valuation (ι (w756387 (2 * g))) ^ m 0 * V.valuation (ι (w756387 (2 * g + 1))) ^ m 1)
          ≤ V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1) := by gcongr
        _ < 1 * V.valuation (ι (w756387 (2 * g))) ^ (2 * g + 1) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr w598398)
        _ = _ := one_mul _
    set α := algebraMap L (FractionRing A) a with hα
    set β := algebraMap L (FractionRing A) b with hβ
    have hα0 : α ≠ 0 := by rw [hα]; exact (map_ne_zero _).mpr ha0
    set c : L := b ^ (2 * g) / a ^ (2 * g + 1) with w839225
    have hγ : algebraMap L (FractionRing A) c = β ^ (2 * g) / α ^ (2 * g + 1) := by
      rw [w839225, map_div₀, map_pow, map_pow]
    have w962362 : V.valuation (algebraMap L (FractionRing A) c) = 1 := by
      rw [hγ, map_div₀, map_pow, map_pow, ← hvb, ← hva, w813154, div_self w598398]
    have w515693 : c ∈ O := hK2 c (by rw [← hLK]; exact (V.valuation_le_one_iff _).mp w962362.le)
    obtain ⟨w419730, w155119, w632602⟩ := w418967 ⟨c, w515693⟩
    have hres : residue O ⟨c, w515693⟩ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at w632602
      have := (w417284 w419730).mp w632602
      rw [w155119, ← hLK, w962362] at this
      exact lt_irrefl _ this
    set ε := MvPolynomial.eval ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A))) / α ^ (2 * g + 1) with w262948
    have w294612 : V.valuation ε < 1 := by
      rw [w262948, map_div₀, map_pow, ← hva]
      exact (div_lt_one₀ (zero_lt_iff.mpr w598398)).mpr hE
    have w090470 : ε ∈ V := (V.valuation_le_one_iff _).mp w294612.le
    have w504942 : (w419730 : FractionRing A) * (w011396 : FractionRing A) ^ (2 * g) - (w491099 : FractionRing A) ^ (2 * g + 1) + ε = 0 := by
      rw [w155119, ← hLK, hγ, w262948]
      have h : (β * w011396) ^ (2 * g) - (α * w491099) ^ (2 * g + 1) + MvPolynomial.eval ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))]
          (G.map (algebraMap L (FractionRing A))) = 0 := by
        rw [hα, hβ, ← w336925, ← hzs]; exact w576019
      have e : β ^ (2 * g) / α ^ (2 * g + 1) * (w011396 : FractionRing A) ^ (2 * g) - (w491099 : FractionRing A) ^ (2 * g + 1) +
          MvPolynomial.eval ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) /
            α ^ (2 * g + 1) = ((β * w011396) ^ (2 * g) - (α * w491099) ^ (2 * g + 1) + MvPolynomial.eval
              ![ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))] (G.map (algebraMap L (FractionRing A)))) / α ^ (2 * g + 1) := by
        field_simp
        ring
      rw [e, h, zero_div]
    obtain ⟨w475497, w081814⟩ : ∃ e : V, (e : FractionRing A) = ε := ⟨⟨ε, w090470⟩, rfl⟩
    have w270265 : w419730 * w011396 ^ (2 * g) - w491099 ^ (2 * g + 1) + w475497 = 0 := by
      apply Subtype.ext
      rw [← w081814] at w504942
      exact w504942
    have w679089 : red w475497 = 0 := (w417284 _).mpr (by rw [w081814]; exact w294612)
    have heqR := congrArg red w270265
    rw [red.map_add, red.map_sub, red.map_mul, red.map_pow, red.map_pow, w679089, w632602, hyr, hzr, add_zero,
      red.map_zero, sub_eq_zero] at heqR
    have w832974 : (D.map (residue O)).v225906 :=
      ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)).1
    have hB : ∀ x ∈ (D.map (residue O)).ring, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0 := by
      intro x hx hx0
      rw [((cells.w930249.w814691 _ g _ w832974).1 x).mp hx]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rw [hx0 _ (by omega), zero_smul]
    have w142592 : ∀ W ∈ D.ring, W.map (residue O) ∈ (D.map (residue O)).ring := fun W hW =>
      ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W hW
    have w227222 : -((2 * g : ℕ) : ℤ) < (Y₀.map (residue O)).order := by
      by_contra hle
      push Not at hle
      apply (HahnSeries.coeff_order_eq_zero.not.mpr w673805)
      have w639332 : ∀ n : ℤ, a * (Y₀.coeff n : L) = (Y (2 * g)).coeff n := fun n => by
        have := congrArg (fun s : L⸨X⸩ => s.coeff n) hya
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul] at this
        rw [← w359842 _ h2g]; exact this.symm
      set n := (Y₀.map (residue O)).order
      rw [HahnSeries.map_coeff]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := (hY _ h2g).2.2 n (by exact_mod_cast hlt)
        rw [← w639332 n, mul_eq_zero] at h0
        have : Y₀.coeff n = 0 := Subtype.ext (h0.resolve_left ha0)
        rw [this, map_zero]
      · have h1 := (hY _ h2g).2.1
        rw [← heq] at h1
        rw [← w639332] at h1
        have w515559 : (Y₀.coeff n : L) = a⁻¹ := by
          field_simp
          rw [mul_comm]; exact h1
        obtain ⟨hn, w240097, hnr⟩ := w418967 (Y₀.coeff n)
        have w242314 : V.valuation (hn : FractionRing A) < 1 := by
          rw [w240097, ← hLK, w515559, map_inv₀, map_inv₀]
          exact inv_lt_one_of_one_lt₀ w505222
        have := (w417284 hn).mpr w242314
        rw [hnr] at this
        have := congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) this
        simpa using this
    obtain ⟨t, w846707, w272961⟩ := w316206.w554210 hg _ hB _ _ (w142592 Y₀ w896554) (w142592 Z₀ w901225)
      w673805 w393373 w227222 _ hres heqR.symm
    obtain ⟨t', ht'⟩ := IsLocalRing.residue_surjective t
    obtain ⟨w873167, w619818, w709234⟩ := w418967 t'
    have hτ1 : V.valuation (w873167 : FractionRing A) = 1 := hv1 w873167 (by
      rw [w709234, ht']; exact fun h => w846707 (by simpa using congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) h))
    have w551961 : (w873167 : FractionRing A) ≠ 0 := fun h => by rw [h, map_zero] at hτ1; exact zero_ne_one hτ1
    have w814361 : β ≠ 0 := fun h => by
      have := lt_of_lt_of_le zero_lt_one (w112245 _ w440167)
      rw [hvb, h, map_zero] at this
      exact lt_irrefl _ this
    refine ⟨b * t', ?_, ?_, ?_⟩
    · have w055743 : b ≠ 0 := fun h => w814361 (by rw [hβ, h, map_zero])
      have w758230 : (t' : L) ≠ 0 := fun h => w551961 (by rw [w619818, ← hLK, h, map_zero])
      exact mul_ne_zero w055743 w758230
    · rw [map_mul, map_mul, ← hβ, ← hvb, hLK t', ← w619818, hτ1, mul_one]
    · have w652954 : ι (w756387 (2 * g + 1)) / algebraMap L (FractionRing A) (b * t') - 1 =
          ((w011396 : FractionRing A) - w873167) / w873167 := by
        rw [hzs, map_mul, hLK t', ← w619818, ← hβ]
        field_simp
      rw [w652954, map_div₀, hτ1, div_one]
      have hd : red (w011396 - w873167) = 0 := by
        rw [red.map_sub, hzr, w709234, w272961, ht', sub_self]
      have := (w417284 _).mp hd
      exact this
  have w810637 : V.valuation ((2 * g : ℕ) : FractionRing A) = 1 := by
    have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    have hu : IsUnit ((2 * g : ℕ) : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
    obtain ⟨u, hu'⟩ := hu
    have w264864 : ∀ c : O, algebraMap L (FractionRing A) c ∈ V := fun c =>
      hLK c ▸ (hG _).1.mpr fun n => by
        change (algebraMap L L⸨X⸩ c).coeff n ∈ O
        rw [w686387, HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs
        · exact c.2
        · exact O.zero_mem
    have e1 : ((2 * g : ℕ) : FractionRing A) = algebraMap L (FractionRing A) ((u : O) : L) := by
      rw [hu', SubringClass.coe_natCast, map_natCast]
    have h1 := (V.valuation_le_one_iff _).mpr (w264864 u)
    have h2 := (V.valuation_le_one_iff _).mpr (w264864 (u⁻¹ : Oˣ))
    have w728137 : V.valuation (algebraMap L (FractionRing A) ((u : O) : L)) *
        V.valuation (algebraMap L (FractionRing A) (((u⁻¹ : Oˣ) : O) : L)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : ((u : O) : L) * (((u⁻¹ : Oˣ) : O) : L) = 1 := by
        rw [← MulMemClass.coe_mul]; simp
      simp [this]
    rw [e1]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt h2
      rw [w728137] at this
      exact lt_irrefl _ this)
  have htop : IntermediateField.adjoin L {ι (w756387 (2 * g)), ι (w756387 (2 * g + 1))} = ⊤ :=
    w587012.w477668 cells hg (D.map O.subtype)
      ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ O.subtype).1 (w756387 (2 * g)) (w756387 (2 * g + 1))
      (by rw [w359842 _ h2g]; exact (hY _ h2g).2) (by rw [w359842 _ w440167]; exact (hY _ w440167).2)
  have w337904 := w122405.w555494 w518406 V hg _ _ w hw0 G w391614 w576019
    (w112245 _ h2g) (by rw [hwv, w813154]) hwz w810637 htop
  obtain ⟨z₀, hyz, w525093, w531444⟩ : ∃ z₀ : V, ι (w756387 (2 * g)) ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} ∧
      red z₀ ∈ (D.map (residue O)).ring ∧ (red z₀).order < 0 := by
    set c₀ := (Y (2 * g)).coeff 0
    set x : A := w756387 (2 * g) - algebraMap L A c₀ with w099048
    have hxval : (x : L⸨X⸩) = Y (2 * g) - HahnSeries.C c₀ := by
      rw [w099048, Subalgebra.coe_sub, w359842 _ h2g]
      rw [← w686387]; rfl
    have hx0 : x ≠ 0 := by
      intro hx
      have e := congrArg (fun s : A => (s : L⸨X⸩).coeff (-((2 * g : ℕ) : ℤ))) hx
      simp only [hxval, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, HahnSeries.coeff_sub, HahnSeries.C_apply,
        HahnSeries.coeff_single] at e
      rw [(hY _ h2g).2.1, if_neg (by omega)] at e
      simp at e
    obtain ⟨a₁, W₀, w783065, hWr, hxa⟩ := (hG x).2.2 hx0
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, w428092 _ w783065⟩).2.1 W₀ w783065 rfl
    refine ⟨h, ?_, ?_, ?_⟩
    · have hsplit : w756387 (2 * g) = algebraMap L A a₁ * ⟨_, w428092 _ w783065⟩ + algebraMap L A c₀ := by
        rw [← sub_eq_iff_eq_add, ← w099048]
        apply Subtype.ext
        change (x : L⸨X⸩) = algebraMap L L⸨X⸩ a₁ * W₀.map O.subtype
        rw [hxa, w686387, HahnSeries.C_mul_eq_smul]
      rw [hsplit, map_add, map_mul, ← hLK, ← hLK, ← hh]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self L _)) (IntermediateField.algebraMap_mem _ _)
    · rw [hr]
      exact ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ w783065
    · rw [hr]
      have w832974 : (D.map (residue O)).v225906 :=
        ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)).1
      have w534733 : W₀.map (residue O) ∈ (D.map (residue O)).ring :=
        ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ w783065
      have w354342 := ((cells.w930249.w814691 _ g _ w832974).1 _).mp w534733
      have hc0 : (W₀.map (residue O)).coeff 0 = 0 := by
        have e : (x : L⸨X⸩).coeff 0 = 0 := by
          rw [hxval, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same]
          exact sub_self _
        rw [hxa] at e
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          exact hx0 (Subtype.ext (by rw [hxa, zero_smul]; rfl))
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul, mul_eq_zero, ha₁, false_or] at e
        simp only [HahnSeries.map_coeff]
        have : W₀.coeff 0 = 0 := Subtype.ext e
        rw [this, map_zero]
      by_contra w359965
      push Not at w359965
      apply hWr
      rw [w354342]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.cast_zero, neg_zero, hc0, zero_smul]
      · have : (W₀.map (residue O)).coeff (-(l : ℤ)) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) w359965)
        rw [this, zero_smul]
  have hO : ∀ c : L, algebraMap L (FractionRing A) c ∈ V ↔ c ∈ O := by
    intro c
    rw [hLK]
    refine ⟨hK2 c, fun hc => (hG _).1.mpr fun n => ?_⟩
    change (algebraMap L L⸨X⸩ c).coeff n ∈ O
    rw [w686387, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs
    · exact hc
    · exact O.zero_mem
  have hρ : ∀ c : O, ∃ h : V, (h : FractionRing A) = algebraMap L (FractionRing A) c ∧
      red h = HahnSeries.C (residue O c) := by
    intro c
    obtain ⟨h, hh, hr⟩ := w418967 c
    exact ⟨h, by rw [hh, hLK], hr⟩
  have w502249 := w356536.w127794 O V red (residue O) w417284 hO hρ z₀ w531444
  have w316654 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∃ P Q : Polynomial (ResidueField O), Q ≠ 0 ∧
      (D.map (residue O)).f j * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
    intro j _
    have hmem : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, w428092 _ hmem⟩).2.1 (D.f j) hmem rfl
    obtain ⟨q, hq, hqv⟩ := w337904 h h.2
    have hqV : q ∈ V := by
      have hd : (h : FractionRing A) - q ∈ V := (V.valuation_le_one_iff _).mp hqv.le
      have := V.sub_mem h.2 hd
      rwa [sub_sub_cancel] at this
    have hq' : q ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} :=
      (IntermediateField.adjoin_simple_le_iff.mpr hyz) hq
    obtain ⟨P, Q, hQ, hPQ⟩ := w502249 q hq' hqV
    refine ⟨P, Q, hQ, ?_⟩
    have hdiff : red (h - ⟨q, hqV⟩) = 0 := by
      rw [w417284]
      exact hqv
    have e := red.map_sub h ⟨q, hqV⟩
    rw [hdiff] at e
    have w380158 : red h = red ⟨q, hqV⟩ := sub_eq_zero.mp e.symm
    rw [← hPQ, ← w380158, hr]
    rfl
  obtain ⟨w047994, w413276, w146387, h1⟩ := w316654 (2 * g) h2g
  obtain ⟨w260135, w565278, w376242, h2⟩ := w316654 (2 * g + 1) w440167
  have w832974 : (D.map (residue O)).v225906 :=
    ((cells.w930249.w814691 O g D hD).2.2.2.2.2.1 _ (residue O)).1
  have w295639 := (cells.w930249.w814691 _ g _ w832974).2.1
  have hm1 := w267896.w532035.mp (w295639 (2 * g) le_rfl)
  have w304552 := w267896.w532035.mp (w295639 (2 * g + 1) (by omega))
  have w473837 := ((cells.w930249.w811665 (ResidueField O) g (D.map (residue O)).ring).2
    (D.map (residue O)) w832974 rfl).2.1
  exact w676218.w742219 hg _ w473837 (red z₀) w525093 w531444 _ _ hm1.1 w304552.1 hm1.2.1 w304552.2.1
    ⟨w047994, w413276, w146387, h1⟩ ⟨w260135, w565278, w376242, h2⟩

theorem w939481 (cells : v174840) (w518406 : w332347) (w290733 : v878938) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.v225906)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ w371391 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      w707149 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O :=
  w499217.w258262 O D Y F cells w290733 hg hD hY hF
    (w705455 O D Y F cells w518406 w290733 hg hs hD hY hF)

end w439130.w705092.w541206.w911996.w985002
