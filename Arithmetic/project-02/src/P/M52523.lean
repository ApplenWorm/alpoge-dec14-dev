import P.M96812
import P.M72284
import P.M05004
import P.M39343
import P.M91406
import P.M57699
import P.M23900
import P.M38194
import P.M62615
import P.M72437
import P.M24831
import P.M63822
import P.M95483
import P.M53667
import P.M11845
import P.M60484
import P.M05000
import P.M93785
import P.M81782
import P.M46211
import P.M95111
import P.M79074
import P.M91594

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module Polynomial w439130.V.w618655
open v746865

namespace w718649

theorem w833966 {G : ℕ → ℕ} (hG : V.w618655.w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos)
    (Nat.le_self_pow (by omega) _)) (hG.2 b)

theorem v312080 {G : ℕ → ℕ} (hG : V.w618655.w767388 G) (b : ℕ) : Monotone fun n => G^[n] b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (w833966 hG _).le

theorem w028071 {g d : ℕ} (hd : d ≤ g) : 2 * g * d ^ d ≤ (g + 2) ^ (g + 2) := by
  have h1 : d ^ d ≤ (g + 2) ^ g :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) hd)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g * d ^ d ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul h2 h1
    _ = (g + 2) ^ (g + 2) := by ring

theorem v159485 {G G' : ℕ → ℕ} (hL : V.w618655.Lift G G') {g d : ℕ} (hd : d ≤ g) {ε : ℝ}
    (w316566 : ε ≤ 1) :
    (1 + ε) * g * Real.log ((d : ℝ) ^ d) + |((G (G g) : ℕ) : ℝ)| ≤ G' g := by
  have hG := hL.1
  have w463900 : Real.log ((d : ℝ) ^ d) ≤ (d : ℝ) ^ d := Real.log_le_self (by positivity)
  have hn : 2 * g * d ^ d ≤ G (G g) :=
    le_trans (w028071 hd) (le_trans (hG.2 g) (w833966 hG _).le)
  have hn' : ((2 * g * d ^ d : ℕ) : ℝ) ≤ (G (G g) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h2 : 2 * G (G g) ≤ G (G (G g)) := by
    have := hG.2 (G (G g))
    have h3 : 2 * G (G g) ≤ (G (G g) + 2) ^ (G (G g) + 2) := by
      calc 2 * G (G g) ≤ (G (G g) + 2) ^ 2 := by nlinarith
        _ ≤ (G (G g) + 2) ^ (G (G g) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have w832365 : G^[3] g ≤ G^[99] g := v312080 hG g (by norm_num)
  have h4 : G (G (G g)) ≤ G' g := le_trans w832365 (hL.2 g)
  have w110434 : ((2 * G (G g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast le_trans h2 h4
  push_cast at w110434
  rw [abs_of_nonneg (by positivity)]
  have e1 : (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * (d : ℝ) ^ d := by
    have w308160 : 0 ≤ Real.log ((d : ℝ) ^ d) := by
      rcases Nat.eq_zero_or_pos d with rfl | w579870
      · simp
      · exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast w579870))
    have hg0 : (0 : ℝ) ≤ g := by positivity
    calc (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * Real.log ((d : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right _ w308160
          nlinarith
      _ ≤ 2 * g * (d : ℝ) ^ d := mul_le_mul_of_nonneg_left w463900 (by positivity)
  linarith

theorem v873665 {F : Type} [Field F] [NumberField F] (S : Set (FinitePlace F)) :
    0 ≤ w563039 S + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : 0 ≤ w563039 S :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h2 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  linarith [Real.log_nonneg h2]

end w718649

theorem w718649 : w243632 := by
  intro G G' hL hP g d hd
  have hG := hL.1
  have w341614 := w477828
  have w770440 := w130888 (w611278.w614554 w611278.w406194
    w611278.w151096 w611278.w066754 w611278.w808258) w341614
  have w926297 := w606633 w395032 w341614
  have w444168 := w011058
  have w855606 := w470330
  have hgg : g ≤ G g := (w718649.w833966 hG g).le
  have w795580 : g * d ^ d ≤ G g := by
    have := w718649.w028071 hd
    have := hG.2 g
    nlinarith [Nat.zero_le (g * d ^ d)]
  set ε' : ℝ := 1 / ((G g : ℕ) + 1 : ℝ) with hε'
  have hε'0 : 0 < ε' := by positivity
  have w131525 : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]
  have w243958 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hgg 1
  have hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        w266979 y ≤ (1 + ε') * (w563039 (w079489 y) + Real.log |(NumberField.discr L : ℝ)|) +
          ((G (G g) : ℕ) : ℝ) := by
    intro L _ _ hL y hy
    exact hP (G g) d (le_trans hd hgg) L (le_trans hL w795580) y hy
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have w728137 : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact w728137.ne_zero hf.symm
  have w432456 : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (w432456 ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have w779935 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have w543707 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [w543707]; exact separable_prod_X_sub_C_iff.2 w779935))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← w432456]
  have w137697 := v746865.w388593.w057682 w341614 w770440 w926297 w444168 hε'0 hB' hF f β w779935
    w543707 htop
  have hh : w266979 α = finrank K E * w266979 β := by
    unfold w266979
    rw [← w855606 K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  have hc := w718649.v159485 hL hd w131525
  have hs := w718649.v873665 (F := F) {w : FinitePlace F | ¬ w966096 f w}
  have hx := mul_le_mul_of_nonneg_right w243958 hs
  nlinarith

end w439130.w705092.w374723
