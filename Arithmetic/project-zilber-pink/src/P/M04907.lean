module
public import P.M17457
import P.M51352

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961

variable {T : v556251} {ι : Type} [Fintype ι]

theorem w697578 {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (w808111 : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.w857491 s B') ≤ T.rel (R ⊓ B) (T.w857491 s B) := by
  have w544230 : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have w671405 : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have w982678 : T.w857491 s B ≤ B := T.w181628 s hs B hB
  have w513522 : T.w857491 s B' ≤ B' := T.w181628 s hs B' hB'
  have w717890 : T.w857491 s B ≤ T.w857491 s B' := (v556251.w369498 s hB hB').2 w808111
  have w181890 : R ≤ T.w857491 (-s) R := by
    have h := v556251.w884251 (S := R) (show -s ≤ 0 by linarith) hR
    rwa [v556251.w033000 hR] at h
  have hR' : T.w857491 s (T.w857491 (-s) R) = R := by
    rw [← v556251.w571527 s (-s) hR, add_neg_cancel, v556251.w033000 hR]
  have w717726 : R ⊓ T.w857491 s B' = T.w857491 s (T.w857491 (-s) R ⊓ B') := by
    rw [v556251.w328765 s (T.w647272 _ R hR) hB', hR']
  have w456038 : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.w961613 (R ⊓ B') B, inf_assoc, inf_eq_right.2 w808111]
  have w475049 : T.rel (R ⊓ B) (R ⊓ T.w857491 s B) = T.rel (R ⊓ B) (T.w857491 s B) := by
    rw [← T.w961613 (R ⊓ B) (T.w857491 s B), inf_assoc, inf_eq_right.2 w982678]
  have w303567 : T.rel (R ⊓ B') (R ⊓ T.w857491 s B') = T.rel (R ⊓ B') (T.w857491 s B') := by
    rw [← T.w961613 (R ⊓ B') (T.w857491 s B'), inf_assoc, inf_eq_right.2 w513522]
  have w824431 : T.rel (R ⊓ T.w857491 s B') (R ⊓ T.w857491 s B) = T.rel (R ⊓ T.w857491 s B') (T.w857491 s B) := by
    rw [← T.w961613 (R ⊓ T.w857491 s B') (T.w857491 s B), inf_assoc, inf_eq_right.2 w717890]
  have w353047 : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.w857491 s B') (T.w857491 s B) := by
    rw [w717726, v556251.w530617 s ((T.C ι).inf_mem (T.w647272 _ R hR) hB') hB]
    exact w357961.w289466.w473026 _ (inf_le_inf_right B' w181890) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.w857491 s B)
    (inf_le_inf_left R w982678) (inf_le_inf_left R w808111)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.w857491 s B') (C := R ⊓ T.w857491 s B)
    (inf_le_inf_left R w717890) (inf_le_inf_left R w513522)
  rw [w456038, w475049] at h1
  rw [w303567, w824431] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.w857491 s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.w857491 s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end w883580.Field.w682013
