module
public import P.M98546

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
variable (R) in
structure w623087 (t : L) (P : v921748 k L) (Q : v921748 w091031 w084172) : Prop where
  le_one : P.1 t ≤ 1
  w047497 : P.ev t ∈ R.w946951
  w369929 : Q.1 (R.v711957 t) ≤ 1
  w376292 : ∀ f ∈ w557198 k t, f ∈ R.W → Q.ev (R.v711957 f) = R.w593247 (P.ev f)

variable {t : L}

theorem w595652.w409602 (ht : R.w595652 t) (hg : w236986 k L = w236986 w091031 w084172) {P : v921748 k L}
    (hP : P.1 t ≤ 1) (w573381 : P.ev t ∈ R.w946951) : ∃ Q, R.w623087 t P Q := by
  have htA : R.v711957 t ∈ w557198 w091031 (R.v711957 t) := w516121.2 fun _ h => h
  have w000881 : ∀ f ∈ w557198 k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ w557198 k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.v711957 (f - algebraMap k L (P.ev f)) = R.v711957 f - algebraMap w091031 w084172 (R.w593247 (P.ev f)) ∧
      R.v055553 (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf w784762
    have he := ht.w047497 hf w784762 hP w573381
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem w784762 he, by
      rw [w423410 w784762 he, w976139], ?_⟩
    rw [P.w362701 (a := 0) (by simpa using P.w350113 (hf P hP))]
    simp
  let I : Ideal (w557198 w091031 (R.v711957 t)) :=
    { carrier := {b | ∃ f ∈ w557198 k t, f ∈ R.W ∧ R.v711957 f = b ∧
        R.v055553 (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, w784762, w741467, hfv⟩ ⟨g, hg', w198414, hgb, w247319⟩
        refine ⟨f + g, add_mem hf hg', add_mem w784762 w198414, by
          rw [w484795 w784762 w198414, w741467, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.w265443 (hf P hP) (hg' P hP), map_add]
        exact R.v055553.map_add_lt hfv w247319
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.w362701 (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, w784762, hfb, hfv⟩
        obtain ⟨g, hg', w198414, w783857⟩ := ht.w251483 hg c.2
        have w112245 := ht.w047497 hg' w198414 hP w573381
        refine ⟨g * f, mul_mem hg' hf, mul_mem w198414 w784762, by
          rw [w307955 w198414 w784762, w783857, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.w254328 (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (w800039.1 w112245)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.v711957 t - algebraMap w091031 w084172 (R.w593247 (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := w000881 t (w516121.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.v711957 t = algebraMap w091031 w084172 (R.w593247 (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, w784762, hf1, hfv⟩ => ?_
    have w198414 : f - 1 ∈ R.W := sub_mem w784762 (one_mem _)
    have w247319 : R.v055553 (f - 1) < 1 := by
      rw [← v802981 w198414, w423410 w784762 (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.w362701 (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.w159451 h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have w673740 : c • (f - 1) ∈ R.W := w800039.2 hc.le
    have w970366 : c • (f - 1) ∈ w557198 k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.w047497 w970366 w673740 hP w573381
    have w956409 : R.v055553 (algebraMap k L c⁻¹) = R.v055553 (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.w265443 (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (w970366 P hP))),
      P.w254328 hPc (w970366 P hP), P.w362701 (f := (1 : L)) (a := 1) (by simp),
      P.w362701 (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.v055553.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, w956409]
    exact (mul_le_of_le_one_right' (w800039.1 hce)).trans_lt w247319
  obtain ⟨Q, w556976, w687786⟩ := w990304 (w557198 w091031 (R.v711957 t)) I h0 h1
  refine ⟨Q, hP, w573381, w556976 _ htA, fun f hf w784762 => Q.w362701 ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := w000881 f hf w784762
  exact w687786 ⟨_, sub_mem (ht.w963770 hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem w595652.w612455 (ht : R.w595652 t) (hg : w236986 k L = w236986 w091031 w084172) {P : v921748 k L}
    {Q Q' : v921748 w091031 w084172} (h : R.w623087 t P Q) (h' : R.w623087 t P Q') : Q = Q' := by
  by_contra w713276
  obtain ⟨m₀, hm⟩ := w141631 ht.transcendental h.w369929
  obtain ⟨b, hb, w277002, w959584, w161357⟩ := hm m₀ le_rfl {Q'}
  have w472038 : Q'.v121985 b = 0 := by
    rw [w161357 Q' (Finset.mem_singleton_self _) (Ne.symm w713276), Finsupp.smul_apply,
      w354703.2 h'.w369929, smul_zero, neg_zero]
  have w203463 : b ∈ w557198 w091031 (R.v711957 t) := fun Q'' w293485 => (hb Q'').trans (by
    rw [Finsupp.smul_apply, w354703.2 w293485, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, w784762, rfl⟩ := ht.w251483 hg w203463
  have w307765 : Q.ev (R.v711957 f) = 0 :=
    (Q.w406644 ((Q.w866371 _).1 (by omega))).2 ((Q.v456744 w277002).1 (by omega))
  have w970897 : Q'.ev (R.v711957 f) ≠ 0 := fun e =>
    absurd ((Q'.v456744 w277002).2 ((Q'.w406644 ((Q'.w866371 _).1 w472038.ge)).1 e)) (by omega)
  exact w970897 ((h'.w376292 f hf w784762).trans ((h.w376292 f hf w784762).symm.trans w307765))

end v760493

end w439130.w250134
