module
public import P.M42796
public import P.M98102
public import P.M51302
public import P.M12300

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w250505 (w : w178017 L) {k : ℕ} (E : w.w555175 k) : ℝ :=
  2 * E.w492462 * (∑ v, w.v319926 (E.z v) + w.w809109 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462))

private theorem w420380 {K : Type} [Field K] (s : OnePoint K) : w904492.v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [w904492.v749107]
  | coe a => simp [w904492.v749107]

private theorem w228954 {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (w904492.v749107 s).1 * (w904492.v749107 t).2 - (w904492.v749107 s).2 * (w904492.v749107 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [w904492.v749107]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [w904492.v749107]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [w904492.v749107, sub_eq_zero] using hab

private theorem w936940 (w : w178017 L) {k : ℕ} (E : w.w555175 k) (P : Nat.Primes) (hP : P ∈ w.w467740)
    (nd : Fin k → OnePoint (w637941 P)) (hnd : Function.Injective nd)
    (w908846 : ∀ v, w546321 (w.ι P hP) (E.w858857 v) (w904492.v749107 (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.w858857 v 0 0 * E.w858857 v' 0 1 - E.w858857 v 0 1 * E.w858857 v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have w557112 : w.ι P hP (E.w858857 v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at w557112
  have hx := w908846 v
  have hy := w908846 v'
  simp only [w546321] at hx hy
  set a0 : w637941 P := w.ι P hP (E.w858857 v 0 0)
  set a1 : w637941 P := w.ι P hP (E.w858857 v 0 1)
  set w277002 : w637941 P := w.ι P hP (E.w858857 v' 0 0)
  set w747348 : w637941 P := w.ι P hP (E.w858857 v' 0 1)
  set x := w904492.v749107 (nd v)
  set y := w904492.v749107 (nd v')
  have hb : w277002 ≠ 0 ∨ w747348 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w959680 : w.ι P hP (E.w858857 v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at w959680
    have e0 : w.ι P hP (E.w858857 v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.w858857 v' 0 1) = 0 := hcon.2
    rw [e0, e1] at w959680
    simp at w959680
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : w277002 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : w747348 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := w228954 (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have w350689 : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, w350689] at w557112
  simp at w557112

open Classical in
theorem w232938 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {k : ℕ} (E : w.w555175 k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.w467740) (nd : Fin k → OnePoint (w637941 P)), Function.Injective nd →
      (∀ v, w546321 (w.ι P hP) (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.v040221 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : L × L), p ≠ 0 →
        w225675 ((E.h w.W.mass).v892529 p) ^ 2 ≤ w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.w953472 (2 * (Fintype.card w.D : ℝ) * w250505 w E / ω.Λ) fun P => ∀ hP : P ∈ w.w467740,
      ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w546321 (w.ι P hP) (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.v040221 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : L × L), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ w225675 ((E.h w.W.mass).v892529 p) ^ 2 + 1 := by
  obtain ⟨w336717, w182489, hsum, w418967⟩ := w.w949725.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.w467740) (nd : Fin k → OnePoint (w637941 P)), Function.Injective nd →
      (∀ v, w546321 (w.ι P hP) (E.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.v040221 P (E.z v)) → ∀ (s : OnePoint (w637941 P)) (p : L × L), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          w225675 ((E.h w.W.mass).v892529 p) ^ 2 + 2 * w336717 (w.w526876 P hP) := by
    intro P hP nd hnd w908846 z hz s p hp
    let pr := w.w526876 P hP
    let E' : w904492.v999155 (w.A.res P).M k :=
      { g := fun v => (E.w858857 v).map (w.ι P hP)
        det := fun v => by rw [w302447 _ _ (E.one v)]; exact one_ne_zero
        w560302 := fun v v' hvv' => w378517 _ (w936940 w E P hP nd hnd w908846 hvv')
        z := fun v => w.w420401 pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.w374367 hP]; exact w.w815911 hP (E.int v) }
    have w745764 : E.w540751 pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : w926984 (P : ℕ) (Finset.univ.image nd) z s = E'.v565840.v892529 (w904492.v749107 s) := by
      refine w986345 (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := w908846 v
        simp only [w546321] at this
        simp only [w904492.v999155.v957874, E', Matrix.map_apply]
        exact this
      · intro v
        show w.w420401 pr (E.z v) = z (nd v)
        rw [hz v, w.w374367 hP]
    rw [h1]
    exact (w418967 pr E' w745764).1 p (w904492.v749107 s) hp (w420380 s)
  refine ⟨fun P hP nd hnd w908846 z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd w908846 z hz s p hp]
    linarith [w182489 (w.w526876 P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.w467740 then w336717 (w.w526876 P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact w182489 _
      · exact le_rfl
    set w396367 : ℝ := (Fintype.card w.D : ℝ) with w223204
    have w043565 : ∑ P ∈ ω.S, g P * Real.log P ≤ w396367 * w250505 w E := by
      let pa : ω.S → v921748 L := fun P => w.w526876 P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have w036682 : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = w396367 * (w336717 (pa P) * w.w866283 (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.w467740 := hω (Finset.mem_coe.2 P.2)
        have w195663 : w396367 ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [w223204]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = w396367 * (a * (l / w396367)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, w396367 * (w336717 (pa P) * w.w866283 (pa P)) := Finset.sum_congr rfl w036682
        _ = w396367 * ∑ r ∈ ω.S.attach.image pa, w336717 r * w.w866283 r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ w396367 * w250505 w E := by
            have w195663 : 0 ≤ w396367 := by rw [w223204]; positivity
            gcongr
            exact hsum _
    refine v052466.w953472.mono ω (v052466.w965994 ω g hg0 (K := 1 / 2) (by norm_num) w043565)
      (le_of_eq (by ring)) ?_
    intro P _ w220496 hP nd hnd w908846 z hz s p hp
    have hlt : w336717 (w.w526876 P hP) < 1 / 2 := by
      have := w220496
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd w908846 z hz s p hp]
    linarith

end w883580.Field.v690086
