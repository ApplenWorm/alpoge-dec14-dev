module
public import P.M86618
public import P.M34069

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

variable {w : w883580.w178017}

def w539914 (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (kl w202795 : ℕ) : w566519 where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + w202795
  w751549 := mul_pos hh (Real.exp_pos _)
  w890138 := hη
  w551512 := w018422

def w257361 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    w889322 w (w536022 κ m → ZMod N) :=
  w889322.smul ((5 * m : ℝ≥0)⁻¹)
    (push (v663963 (Equiv.prodComm (w536022 κ m → ZMod N) ↥𝓔) (v477383.w546029 _)
      (w062687 (5 * m : ℝ≥0) Prod.fst (w204465 (w := w) 𝓔 N ϖ R))))

def w337022 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    w889322 w (w536022 κ m → ZMod qs) :=
  v243971 1 (fun _ => qs) (w257361 (w := w) 𝓔 N ϖ R)

def w983083 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : w889322 w (w536022 κ m → ZMod qs) :=
  w889322.smul 5 (w792382 (1 / 5) (fun _ => q') (w337022 (w := w) 𝓔 N ϖ R qs))

end w920300.Base
