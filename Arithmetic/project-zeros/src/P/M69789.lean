module
public import P.M58991
public import P.M64209
public import P.M19577

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w645948
open v747052 v747052.Sub v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem v047842 {R : Type} [CommRing R] {M : v747052.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (v089970 M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [w228837]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem w287448 {ℓ : ℕ} (hT : T.v001542 ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.w857491 (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.w944867 _ _ w909028
  rw [ht]
  refine (v047842 _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [v708928]; exact v146988 _ hY
    _ = T.w857491 (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.w857491 (padicValInt ℓ c) (T.o.pow κ) := (w369498 _ hO w909028).2 (w458927 _ T.o)

theorem w382817 (hI : T.v229830 I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.w857491 q I) + T.rel Y (T.w857491 q (T.o.pow ι)) = ENNReal.ofReal (q * T.v857391 I) := by
  have w054873 : T.rel Y (T.w857491 q (T.o.pow ι)) = T.rel (Y ⊔ T.w857491 q I) (T.w857491 q I) := by
    rw [w924590.w899563]
    refine w924590.v518576 _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [w054873, ← T.rel_add le_sup_right (sup_le hY (T.w181628 q hq I hI.1)), w257410.w407204 hI hq]

theorem w868088 (hI : T.v229830 I) (hI' : T.v229830 I') (hr : T.v857391 I = T.v857391 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.w857491 q (T.o.pow ι) = Y' ⊔ T.w857491 q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.w857491 q I) = T.rel I' (Y' ⊔ T.w857491 q I') := by
  have e := w382817 hI hY hq
  have e' := w382817 hI' hY' hq
  rw [← w924590.w899563 _ Y, h, w924590.w899563, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem w001949 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.w857491 (n * q) I) ≤ n * T.rel I (Y ⊔ T.w857491 q I) := by
  induction n with
  | zero => simp [w033000 hI, T.w644840 le_sup_right]
  | succ n ih =>
    have w712970 : T.w857491 q I ∈ T.C ι := T.w647272 q I hI
    have w449436 : T.rel (Y ⊔ T.w857491 (n * q) I) (Y ⊔ T.w857491 ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.w857491 q I) := by
      rw [w924590.w513545 _ le_sup_left,
        ← w530617 ((n : ℝ) * q) hI ((T.C ι).supClosed hY w712970),
        w268126 _ hY w712970, show T.w857491 ((n + 1 : ℕ) * q) I = T.w857491 (n * q) (T.w857491 q I) by
          rw [← w571527 _ _ hI]; push_cast; ring_nf]
      exact w924590.w895721 _ _ (sup_le_sup_right (T.w181628 _ (by positivity) Y hY) _)
    refine (w924590.w668624 _ _ _ _).trans ((add_le_add ih w449436).trans_eq ?_)
    push_cast; ring

theorem w601561 {H : ℕ → T.Sub ι} (pure : ∀ i, T.v229830 (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.w857491 q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.v857391 (H 0)) ≤ ENNReal.ofReal (q * T.v857391 (H n)) := by
  induction n with
  | zero => rw [T.w644840 h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.w857491 q (T.o.pow ι)) = ENNReal.ofReal (q * T.v857391 (H n)) := by
      rw [← T.w961613, (pure n).2.2 q hq, w257410.w407204 (pure n) hq]
    have e := w382817 (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (w924590.w668624 _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [w924590.w899563, add_assoc]
    exact add_le_add (w924590.w895721 _ _ (sup_le le_sup_left (step n))) ih

end w357961.w645948
