import P.M76444

noncomputable section

namespace w439130.w893729.v425721

open Module NumberField w848704 Filter
open scoped Classical Pointwise

namespace w394153

theorem w870575 {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E)
    {f g : AbsoluteValue w687479 ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.v333875 (fun v => f v + g v) = T.v333875 f + T.v333875 g := by
  unfold Ext.v333875
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem w592110 (hP : v010040.w110534) (Z : Finset w687479) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E w687479) (T : Ext E),
      v010040.Std T ∧ ∀ a ∈ Z, w231743 E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem w042385 (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem w306730 (hP : v010040.w110534) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E w687479]
    (T : Ext E) (φ : K → w687479) (S : Finset K) (hE : ∀ s ∈ S, w231743 E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (v359570.v479243 ⟨w687479, φ, T.fin v⟩ S)).Finite ∧
      T.v333875 (fun v => Real.log (v359570.v479243 ⟨w687479, φ, v⟩ S)) = finrank ℚ E * v840495 φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have w713276 : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 w713276

theorem w515328 {K : Type} (φ : K → w687479) (S : Finset K) : 0 ≤ v840495 φ S := by
  unfold v840495 v319926
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem v247315 {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Finset.univ.image c : Finset K) :=
      ⟨fun ⟨a, ha⟩ => by obtain ⟨j, -, -⟩ := Finset.mem_image.mp ha; exact hι.false j⟩
    simp
  · have : Nonempty (Finset.univ.image c : Finset K) :=
      ⟨⟨c hι.some, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨a, ha⟩ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact le_ciSup (Finite.bddAbove_range fun j => g (c j)) j
    · exact ciSup_le fun j => le_ciSup (f := fun a : (Finset.univ.image c : Finset K) => g a)
        (Finite.bddAbove_range _) ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem w754256 (hP : v010040.w110534) {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E)
    (hT : v010040.Std T) {A B : AbsoluteValue w687479 ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue w687479 ℝ, Real.log (v (M : w687479)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : w687479)) + A v ≤ B v)) :
    T.v333875 A ≤ T.v333875 B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨w581550, hns⟩ := hn M hM
  have hMq : (M : w687479) = up (M : E) := (map_natCast (algebraMap E w687479) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.w427449] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have w372082 : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union w581550).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB w581550, hns]; ring
  unfold Ext.v333875
  linarith

end w394153

open w394153 in
theorem w769310 : w934907 := by
  unfold w934907 w075803 w769940
  intro hP hSup w706663 I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, w846707⟩ := hT
    filter_upwards [w369218 hφ (hSup K S T).2, w369218 hφ (hSup K T S).2, hφ.v915263 hs0, hφ.v915263 w846707,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨w515328 _ _, ?_⟩
    obtain ⟨E, _, _, _, w138478, -, hE⟩ := w592110 hP ((S ∪ T ∪ S * T).image (φ i))
    have w660186 : ∀ x ∈ S ∪ T ∪ S * T, w231743 E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨w427920, w459056⟩ := w306730 hP w138478 (φ i) S (fun x hx => w660186 x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨w298886, eT⟩ := w306730 hP w138478 (φ i) T (fun x hx => w660186 x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, w624241⟩ := w306730 hP w138478 (φ i) (S * T) (fun x hx => w660186 x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have w990265 : (fun v => Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ (S * T))) =
        fun v => Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ S) + Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ T) := by
      funext v
      have pS : 0 < v359570.v479243 ⟨w687479, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have w485854 : 0 < v359570.v479243 ⟨w687479, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, w846707⟩
      rw [← Real.log_mul pS.ne' w485854.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (w042385 E).ne' (by rw [← w624241, w990265, w870575 w138478 w427920 w298886, w459056, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, w846707⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := w706663 K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [w369218 hφ hC, w369218 hφ (hSup K S T).2, w369218 hφ (hSup K T S).2, hφ.v915263 hs0,
      hφ.v915263 w846707] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, w138478, w592180, hE⟩ := w592110 hP ((S ∪ T).image (φ i))
    have w660186 : ∀ x ∈ S ∪ T, w231743 E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨w427920, w459056⟩ := w306730 hP w138478 (φ i) S (fun x hx => w660186 x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨w298886, eT⟩ := w306730 hP w138478 (φ i) T (fun x hx => w660186 x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : w687479) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue w687479 ℝ,
        Real.log (v (M : w687479)) + Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ S) ≤
          Real.log L + Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : w687479)) + Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ S) ≤
          Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ T)) := by
      intro v
      have w573381 : 0 < v (M : w687479) := v.pos hMq
      have pS : 0 < v359570.v479243 ⟨w687479, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have w485854 : 0 < v359570.v479243 ⟨w687479, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, w846707⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul w573381.ne' pS.ne', ← Real.log_mul hL'.ne' w485854.ne']
        exact Real.log_le_log (mul_pos w573381 pS) (h1 v).1
      · rw [← Real.log_mul w573381.ne' pS.ne']
        exact Real.log_le_log (mul_pos w573381 pS) ((h1 v).2 hna)
    have key := w754256 hP w138478 w592180 hM w427920 w298886 hle
    rw [w459056, eT] at key
    have hd := w042385 E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold v840495 v319926
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, w138478, -, hE⟩ := w592110 hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have w660186 : ∀ x ∈ insert 1 (Finset.univ.image c), w231743 E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := w306730 hP w138478 (φ i) _ w660186 ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E w138478 ι (fun j => φ i (c j))
      (fun j => w660186 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue w687479 ℝ, v359570.v479243 ⟨w687479, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, w523213, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨w687479, φ i, v⟩
      rw [Finset.insert_eq, hU, w523213]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, v247315 (fun x => v (φ i x)) c]
    have w990265 : (fun v => Real.log (v359570.v479243 ⟨w687479, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (w042385 E).ne' (by rw [← e1, w990265]; exact e2)

end w439130.w893729.v425721
