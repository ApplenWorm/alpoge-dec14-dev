module
public import P.M52396

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField IsDedekindDomain Real Module

theorem w742484 : w337645 := by
  intro w422377 w105017 L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := w105017 L k ρ x (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v w573381 m hm => w422377 L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => w573381.2 (Or.inl hb)) (fun hm₀ => w573381.2 (Or.inr hm₀)) w573381.1 m hm)
  rw [w341241, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end w439130.w642147
