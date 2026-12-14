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
  rintro _ ⟨x, hx, rfl⟩
  exact v041526.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (w228837 t t' x).symm⟩

theorem w287448 {ℓ : ℕ} (hT : T.v001542 ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.w857491 (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have e : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext k i
    simp [← hs k i]
  rw [← hT _ w909028 c hc, e]
  refine (v047842 _ _ _).trans (sup_le_sup_left ?_ _)
  rw [← v708928]
  exact v146988 _ ((v146988 _ hY).trans (w458927 _ _))

theorem w382817 (hI : T.v229830 I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.w857491 q I) + T.rel Y (T.w857491 q (T.o.pow ι)) = ENNReal.ofReal (q * T.v857391 I) := by
  have e : T.rel Y (T.w857491 q (T.o.pow ι)) = T.rel Y (T.w857491 q I) :=
    T.v518576 (by rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY])
  rw [e, ← T.w899563 Y, ← T.rel_add le_sup_right (sup_le hY (w257410.w327335 hI hq)),
    w257410.w407204 hI hq]

theorem w868088 (hI : T.v229830 I) (hI' : T.v229830 I') (hr : T.v857391 I = T.v857391 I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.w857491 q (T.o.pow ι) = Y' ⊔ T.w857491 q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.w857491 q I) = T.rel I' (Y' ⊔ T.w857491 q I') := by
  have e := w382817 hI hY hq
  have e' := w382817 hI' hY' hq
  have fin : T.rel Y' (T.w857491 q (T.o.pow ι)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e'.le)
  rw [← T.w899563 Y (T.w857491 q (T.o.pow ι)), h, T.w899563, hr, ← e'] at e
  exact (ENNReal.add_left_inj fin).1 e

theorem w001949 (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.w857491 (n * q) I) ≤ n * T.rel I (Y ⊔ T.w857491 q I) := by
  induction n with
  | zero => simp [T.w644840, w033000 hI]
  | succ n ih =>
    have w721853 : T.rel (Y ⊔ T.w857491 (n * q) I) (Y ⊔ T.w857491 ((n + 1 : ℕ) * q) I) ≤ T.rel I (Y ⊔ T.w857491 q I) := by
      have hC : Y ⊔ T.w857491 q I ∈ T.C ι := (T.C ι).sup_mem hY (T.w647272 _ _ hI)
      rw [T.w513545 le_sup_left, ← w530617 (n * q) hI hC, w268126 _ hY (T.w647272 _ _ hI), ← w571527 _ _ hI,
        Nat.cast_succ, add_one_mul]
      exact T.w895721 _ (sup_le_sup_right (T.w181628 _ (by positivity) Y hY) _)
    refine (T.w668624 _ (Y ⊔ T.w857491 (n * q) I) _).trans ?_
    rw [Nat.cast_succ (R := ℝ≥0∞), add_one_mul]
    exact add_le_add ih w721853

theorem w601561 {H : ℕ → T.Sub ι} (pure : ∀ i, T.v229830 (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.w857491 q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.v857391 (H 0)) ≤ ENNReal.ofReal (q * T.v857391 (H n)) := by
  induction n with
  | zero => rw [T.w644840 h₀, zero_add]
  | succ n ih =>
    have w721853 := w382817 (pure (n + 1)) (mono n) hq
    rw [w257410.w653006 (pure n) hq] at w721853
    have h₁ : T.rel (H (n + 1)) (H n ⊔ Z) ≤ T.rel (H (n + 1)) (H n ⊔ T.w857491 q (H (n + 1))) :=
      T.w895721 _ (sup_le le_sup_left (step n))
    have h₂ := T.w668624 (H (n + 1)) (H n ⊔ Z) Z
    rw [T.w899563] at h₂
    calc _ ≤ T.rel (H (n + 1)) (H n ⊔ Z) + T.rel (H n) Z + _ := add_le_add h₂ le_rfl
      _ = T.rel (H (n + 1)) (H n ⊔ Z) + (T.rel (H n) Z + _) := add_assoc _ _ _
      _ ≤ _ := (add_le_add h₁ ih).trans w721853.le

end w357961.w645948
