module
public import P.M15920
public import P.M41598

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w973499
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w718779 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.v886155 m r q → E.v886155 m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : w778835 E.w.D q → Θ → w778835 E.w.D q'),
        (∀ (X : w131897 → w778835 E.w.D q) (W : w131897 → Θ) {Γ : Type} [Fintype Γ] (V : w131897 → Γ),
          w369767 (v908891 (v908891 X W) V) → w369767 (v908891 (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : w131897 → w778835 E.w.D q) (W : w131897 → Θ), w369767 (v908891 X W) →
          v780494 (fun o => E.v163401 r X o ≠ E.v163401 r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with w112074
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have w371036 : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ w371036) hq.2.1
  have w744133 : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ w371036) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos w744133 (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => w719335.w914553 (q := q') (m := a)
      ((fun j => ((v690086.w540589.w615066 (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : w369767 (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (w546029 (Γ := (w778835 E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (w778835 E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : w369767 (fun o => (v690086.w540589.w489542 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (v690086.w540589.w407776 (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (v690086.w540589.w490092 (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : w369767 (fun o => ((fun j => (v690086.w540589.w489542 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((v690086.w540589.w489542 (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (w546029 (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := w063112.w949131 h3
    exact h4.comp (v690086.w540589.w407776 (Y := Γ)
      (w719335.w955608 (q := q') (m := a) (D := E.w.D)))
  · intro X W w300802
    have hX : w369767 X := w063112.w812984 w300802
    have hW : w369767 W := w063112.w949131 w300802
    have hY : w369767 (fun o => (W o).2.2) :=
      w063112.w949131 (E := fun o => (W o).2.1)
        (w063112.w949131 (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : w131897 → w778835 E.w.D q₀) (o : w131897),
        E.v163401 r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => w719335.w782113 _ _ _
    have hsub : ∀ o, E.v163401 r X o ≠ E.v163401 r (fun o => w719335.w914553 (q := q') (m := a)
        ((fun j => ((v690086.w540589.w615066 (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o w713276
      by_contra w264725
      push Not at w264725
      apply w713276
      rw [hres, hres]
      funext j
      obtain ⟨w239942, w667311⟩ := w264725 j (Finset.mem_univ _)
      simp only [w719335.w914553, w719335.v815809, w667311, ite_true, v690086.w540589.w615066, w239942,
        dite_true]
      rw [v690086.w540589.w159974, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : w131897 → Prop}, (∀ o, A o → A' o) → v780494 A ≤ v780494 A' := by
      intro A A' h; unfold v780494; exact measureReal_mono fun o ho => h o ho
    have w574403 : ∀ (A A' : w131897 → Prop), v780494 (fun o => A o ∨ A' o) ≤ v780494 A + v780494 A' := by
      intro A A'; unfold v780494; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have w539582 : ∀ {q₀ : ℕ} [NeZero q₀] (Z : w131897 → ZMod q₀), w369767 Z →
        v780494 (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z w512847
      rw [w063112.w134808 w512847 (fun x => ¬ x.val < q₀ / a * a), w932335.v780494, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := v690086.w540589.w405664 (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((w591437.w521121 _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (w574403 _ _).trans (add_le_add (w539582 _ (w591437.w750216 hX j)) (w539582 _ (w591437.w750216 hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have w998319 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast w371036
    have w094685 : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) w998319, one_mul]
      exact_mod_cast hq.2.1
    have w651868 : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') w998319, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.w982104)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have w290764 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.w512968
      simp only [w541013.Υ]
      push_cast
      exact this
    have w665466 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
    have hW' := E.w654594.1.2
    have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := hW'.2.2.1
    have w651980 : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
    have hcR : 1 ≤ E.w229224 := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have w195375 : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans w874779
    have w320978 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le w195375 (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ w320978 (by omega)).trans w651980
    have w288152 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) w290764 2
    have w828013 : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have w216720 : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left w828013 (by linarith)
      linarith
    have w960517 : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ w195375 (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul w960517 w216720 (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := w288152
    have w814361 : E.g.β ≠ 0 := by linarith
    have w019127 : (0 : ℝ) ≤ E.Z := by linarith [E.w472339]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add w094685 w651868) (by positivity) w019127
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ w998319]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ w814361]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end w920300.w541013.w973499

end
