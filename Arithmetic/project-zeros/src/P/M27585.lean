module
public import P.M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w837589

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {r n : ℕ}

def w315448 (I : Set ℝ) (t : w228079 r) : w228079 r := fun i j => I.indicator (t i j)

theorem w786418 {I : Set ℝ} (hI : MeasurableSet I) {t : w228079 r} (ht : w192414 n t) :
    w192414 n (w315448 I t) := by
  intro i
  obtain ⟨hm, ⟨w488775, w259668⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨w488775, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => w259668 m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem w008887 (a : ℝ) : MeasurableSet (w118222 a) :=
  measurableSet_le measurable_const measurable_id

theorem w418294 {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (w861882 a B e) :=
  (hB.diff (w008887 a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem w235003 {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (w058728 a lo B) :=
  ((w008887 a).union
    (Finset.measurableSet_biUnion _ fun e _ => w418294 hB e)).compl

end w920300.w651662.w837589
