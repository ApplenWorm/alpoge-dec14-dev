import P.M47801
import P.M07113

noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w892533 w049056 w866424 w521259 w509455)

theorem w102995 : w915049 := by
  intro ι s n k τ p _ P x v _ hx w573381
  rw [show w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P =
      ev (w080701.w702044 p) (fun _ : ι => n) (fun l => w317477 p (fun _ : w056039 ι Unit s => n) (w080701.w702044 p) (Sum.inl l) *
        w892533 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n (w927159 n k τ l)) P from rfl, w866424]
  refine w521259 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := w509455 (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ w927159 n k τ l * WittVector.truncate n (x w568198) ^ w927159 n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, w573381, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ w927159 n k τ l := by
    calc b = (WittVector.truncate n v ^ w927159 n k τ l * WittVector.truncate n (x w568198) ^ w927159 n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ w927159 n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end w439130.w906888.w735106
