import P.M75553

namespace w595962

open w242173.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def w336057 (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def w463381 (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def w090844 (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def w652623 (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * w463381 Ω x

def w668776 (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def w210963 (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (w040329 x ⬝ᵥ Ω *ᵥ w040329 x + 2 * (w040329 x ⬝ᵥ w040329 s))

noncomputable def w233411 (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * w210963 Ω s fun i => v i + N * n i

noncomputable def v902823 (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(w040329 a.1 ⬝ᵥ w040329 a.2)) * w233411 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def w281524 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure w938826 (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure v354052 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  w121433 : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  w524889 : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : w938826 (Ω.map im)

def w493923 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end w595962
