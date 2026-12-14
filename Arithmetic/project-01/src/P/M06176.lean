import P.M86570
import P.M69786

namespace w595962.v240081.w991617

open Finset w595962.v556251

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [v752461 H s x i] [v752461 H s y j]
  [v752461 H s z k] [v752461 H s u l] [v752461 H s v m] [w175802 H E] [v295377 H C]

instance w885590 : v752461 H s 64 2 := .w338968 (by decide)

instance w561873 : v752461 H s 128 2 := .w338968 (by decide)

instance w808077 : v752461 H s 1000 2 := .w338968 (by decide)

instance : v752461 H s (w874027 x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold w874027
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w632187 E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold w632187 w820816
  have : v752461 H t (w971962 x y z) _ := inferInstance
  have (q) (k : w098372 H t q) := v752461.v080867 (H := H) (s := t) (x := k.val) (y := w552354 x y (w971962 x y z))
    (C := fun k => w974679.bound (E k))
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w899227 E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold w899227
  exact .v558824 inferInstance (by decide)

instance : v752461 H s (w189785 E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold w189785
  exact .v558824 (.v078602 (b := fun _ => .v078602 (b := fun _ => by
    extract_lets N D
    have : v752461 H t N _ := inferInstance
    have : v752461 H t D _ := inferInstance
    infer_instance))) (by decide)

end w595962.v240081.w991617
