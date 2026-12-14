module
public import P.M33264
import P.M38715
import P.M09312
import P.M51352

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431.w844355

open w357961 w920300.w196431

variable {T : v556251} {ι : Type} [Fintype ι]

namespace w648493

theorem w031944 : T.o ∈ T.C Unit := by
  have h := T.w455080 Unit (T.w217317 Unit)
  rwa [w357961.v556251.w972527] at h

theorem w888837 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.v992012 Λ E) (a : ℝ) :
    T.w857491 (a + E) (T.o.pow ι) ≤ T.w857491 a (Λ.pow ι) := by
  have w670529 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have w748830 : Λ.pow ι ∈ T.C ι := w357961.v556251.v027533 hΛ
  rw [w357961.v556251.w571527 a E w670529]
  refine (w357961.v556251.w369498 a (T.w647272 E _ w670529) w748830).mpr ?_
  rw [w357961.v556251.w943659 E w031944]
  exact w357961.v747052.Sub.w671133 hb.1

theorem w281499 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.v992012 Λ E) (a : ℝ) :
    T.w857491 a (Λ.pow ι) ≤ T.w857491 (a + -E) (T.o.pow ι) := by
  have w670529 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have w748830 : Λ.pow ι ∈ T.C ι := w357961.v556251.v027533 hΛ
  rw [w357961.v556251.w571527 a (-E) w670529]
  refine (w357961.v556251.w369498 a w748830 (T.w647272 (-E) _ w670529)).mpr ?_
  rw [w357961.v556251.w943659 (-E) w031944]
  exact w357961.v747052.Sub.w671133 hb.2

theorem w546878 {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.w857491 c A ≤ B) (hfA : T.rel A (T.w857491 c A) ≠ ∞) (hfB : T.rel B (T.w857491 c B) ≠ ∞) :
    (T.rel B (T.w857491 c B)).toReal = (T.rel A (T.w857491 c A)).toReal := by
  have w967238 : T.w857491 c B ≤ T.w857491 c A := (w357961.v556251.w369498 c hB hA).mpr hBA
  have w896707 : T.w857491 c B ≤ B := T.w181628 c hc B hB
  have w010422 : T.w857491 c A ≤ A := T.w181628 c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (w289466.w895721 _ A hAB)
  have w617143 : T.rel B A = 0 := T.w644840 hBA
  have w020316 : T.rel (T.w857491 c B) B = 0 := T.w644840 w896707
  have w209388 : T.rel (T.w857491 c A) A = 0 := T.w644840 w010422
  have w574720 : T.rel (T.w857491 c B) (T.w857491 c A) = 0 := T.w644840 w967238
  have r1 : T.rel (T.w857491 c A) (T.w857491 c B) = T.rel A B := w357961.v556251.w530617 c hA hB
  have e1 := w357961.v556251.w927470 (S := A) (S' := B) (U := T.w857491 c B) hAB' (by rw [w617143]; exact ENNReal.zero_ne_top)
    hfB (by rw [w020316]; exact ENNReal.zero_ne_top)
  have e2 := w357961.v556251.w927470 (S := A) (S' := T.w857491 c A) (U := T.w857491 c B) hfA
    (by rw [w209388]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [w574720]; exact ENNReal.zero_ne_top)
  simp only [w357961.v556251.v498322, w617143, w020316, w209388, w574720, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end w648493

open w648493

variable {Λ : T.Sub Unit}

theorem w291240 (h : v696127 T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.v992012 Λ E) {S : T.Sub ι}
    (hS : T.v229830 S) :
    (T.w340776 Λ h).v229830 (Λ.pow ι ⊓ T.w857491 (-E) S) ∧ (T.w340776 Λ h).v857391 (Λ.pow ι ⊓ T.w857491 (-E) S) = T.v857391 S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have w189081 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have w986608 : Λ ∈ T.C Unit := T.w455080 Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := w357961.v556251.v027533 w986608
  have w512847 : T.w857491 (-E) S ∈ T.C ι := T.w647272 (-E) S hSC
  have hX : Λ.pow ι ⊓ T.w857491 (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ w512847
  have hpure : (T.w340776 Λ h).v229830 (Λ.pow ι ⊓ T.w857491 (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.w857491 (-E) S ⊓ T.w857491 t (Λ.pow ι) = T.w857491 t (Λ.pow ι ⊓ T.w857491 (-E) S)
    have key := congrArg (T.w857491 (-E)) (hSt t ht)
    rw [w357961.v556251.w328765 (-E) hSC (T.w647272 t _ w189081), ← w357961.v556251.w571527 (-E) t w189081,
      ← w357961.v556251.w571527 (-E) t hSC, show -E + t = t + -E by ring] at key
    have w227398 : T.w857491 t (Λ.pow ι) ≤ Λ.pow ι := T.w181628 t ht _ hQ
    have w974735 : T.w857491 t (Λ.pow ι) ≤ T.w857491 (t + -E) (T.o.pow ι) := w281499 w986608 hb t
    rw [w357961.v556251.w328765 t hQ w512847, ← w357961.v556251.w571527 t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans w974735))
    · exact le_inf (le_inf (inf_le_left.trans w227398) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with w839225
  have hc : 0 ≤ c := by rw [w839225]; linarith
  have hcpos : 0 < c := by rw [w839225]; linarith
  have w978978 : T.rel (Λ.pow ι ⊓ T.w857491 (-E) S) (T.w857491 c (Λ.pow ι ⊓ T.w857491 (-E) S)) =
      ENNReal.ofReal (c * (T.w340776 Λ h).v857391 (Λ.pow ι ⊓ T.w857491 (-E) S)) :=
    w357961.v556251.v229830.w530617 hpure hc
  have w612204 : T.rel S (T.w857491 c S) = ENNReal.ofReal (c * T.v857391 S) :=
    w357961.v556251.v229830.w530617 ⟨hSC, hSo, hSt⟩ hc
  have w509380 : T.rel (T.w857491 (-E) S) (T.w857491 c (T.w857491 (-E) S)) = T.rel S (T.w857491 c S) := by
    rw [← w357961.v556251.w571527 c (-E) hSC, add_comm c (-E), w357961.v556251.w571527 (-E) c hSC,
      w357961.v556251.w530617 (-E) hSC (T.w647272 c S hSC)]
  have hsq : T.w857491 c (T.w857491 (-E) S) ≤ Λ.pow ι ⊓ T.w857491 (-E) S := by
    refine le_inf ?_ (T.w181628 c hc _ w512847)
    rw [← w357961.v556251.w571527 c (-E) hSC]
    calc T.w857491 (c + -E) S ≤ T.w857491 (c + -E) (T.o.pow ι) := (w357961.v556251.w369498 _ hSC w189081).mpr hSo
      _ ≤ T.w857491 (0 + E) (T.o.pow ι) := w357961.v556251.w884251 (by rw [w839225]; linarith) w189081
      _ ≤ T.w857491 0 (Λ.pow ι) := w888837 w986608 hb 0
      _ = Λ.pow ι := w357961.v556251.w033000 hQ
  have heq := w546878 w512847 hX hc inf_le_right hsq
    (by rw [w509380, w612204]; exact ENNReal.ofReal_ne_top) (by rw [w978978]; exact ENNReal.ofReal_ne_top)
  rw [w978978, w509380, w612204] at heq
  have h0 : 0 ≤ (T.w340776 Λ h).v857391 (Λ.pow ι ⊓ T.w857491 (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.v857391 S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end w920300.w196431.w844355
