module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField w351061 Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def w428194 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def w039531 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : w339979) (w513829 : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | w428194 U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i w690237 w793388
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, w513829] with i w690237 w793388 hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i w690237
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using w690237

private def w341971 (hL : w339979) (w513829 : ∀ᶠ i in U, 1 ≤ J i) : Ideal (w039531 U J F hL w513829) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai w521748
    simp [hai, w521748]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma w830391 {hL : w339979} {w513829 : ∀ᶠ i in U, 1 ≤ J i} (a : w039531 U J F hL w513829) :
    a ∈ w341971 (F := F) hL w513829 ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma w286993 (hL : w339979) (w513829 : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (w039531 U J F hL w513829 ⧸ w341971 (F := F) hL w513829) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((w830391 _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((w830391 a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : w428194 U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i w690237
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact w690237
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, w830391]
    filter_upwards [hna] with i hi
    simp [hi]

private def w340645 (hL : w339979) (w513829 : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : w039531 U J F hL w513829 ⧸ w341971 (F := F) hL w513829) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma w603910 (hL : w339979) (w513829 : ∀ᶠ i in U, 1 ≤ J i) (a : w039531 U J F hL w513829) :
    ∀ᶠ i in U, w340645 hL w513829 i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (w341971 (F := F) hL w513829) a)).choose_spec
  rw [Ideal.Quotient.eq, w830391] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [w340645] using hi)

theorem w308232 : w007424 := by
  intro hL U J F _ _ w513829
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := w513829.eventually_ge_atTop 1
  have hmax : (w341971 (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (w286993 hL h1)
  letI : Field (w039531 U J F hL h1 ⧸ w341971 (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (w039531 U J F hL h1 ⧸ w341971 (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (w341971 (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, w830391] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨w946322.mk (w039531 U J F hL h1 ⧸ w341971 (F := F) hL h1) (w340645 hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := w603910 (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := w603910 (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, w603910 (F := F) hL h1 a, w603910 (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := w603910 (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, w603910 (F := F) hL h1 a, w603910 (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact w603910 (F := F) hL h1 ⟨a, C, ha⟩

end w439130.V.w564828.v786994
