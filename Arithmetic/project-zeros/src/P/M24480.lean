module

public import P.M51817
public import P.M34854
public import P.M24216
public import P.M24948
public import P.M39989
public import P.M26815
public import P.M64910

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909

open w357961 w357961.w080701 w883580.Field

namespace w923560

variable (S : w923560)

theorem w287948 (j : ℕ) : S.N j = S.P * S.w997774 j :=
  v776857.w287948 S j

theorem w747782 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  v776857.w747782 S j hj

theorem w410180 : S.N 0 = S.Ω * S.w211167 :=
  v776857.w410180 S

end w923560

variable {D : Type} [Fintype D] [DecidableEq D]

namespace w673210

variable {S : w923560} (L : w673210 S D)

theorem w136500 (j : ℕ) (a T : ℤ) : v219170 S.P j a T % S.P = T % S.P :=
  v776857.w136500 S j a T

theorem w275311 (j : ℕ) (a T : ℤ) : (a + w524161 j * v219170 S.P j a T) / S.P = a / S.P :=
  v776857.w275311 S j a T

theorem w824407 (j : ℕ) (a T : ℤ) : |v219170 S.P j a T| < S.P :=
  v776857.w824407 S j a T

theorem w852530 (j : ℕ) (ω : w131897) (c : D) : |L.T j ω c| ≤ S.Ω :=
  v776857.w852530 L j ω c

theorem w536483 (j : ℕ) (hj : j ≤ S.r) :
    w369767 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.w536483 L j hj

theorem w913647 (j : ℕ) (ω : w131897) : w249855 S.P (L.X' j ω) = L.δ j ω :=
  v776857.w913647 L j ω

theorem w090796 (j : ℕ) (hj : j < S.r) :
    v780494 (fun ω => w967518 S.P (S.w997774 j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.w090796 L j hj

theorem w943960 : w704569 (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  v776857.w943960 L

theorem w859888 : w369767 fun ω (j : Fin S.r) => L.H j ω :=
  w203786.w859888 L

theorem w727747 : ∃ (m : ℕ) (C : w131897 → Fin m),
    w369767 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ w704569 C (fun ω => (L.V ω, L.A ω)) ∧
      w704569 (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  w203786.w727747 L

theorem w305066 (j : ℕ) (hj : j < S.r) :
    w704569 (fun ω => (L.v163401 (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  v873289.w305066 L j hj

theorem w169304 (j : ℕ) (hj : j < S.r) :
    w704569 (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.v163401 (j + 1) ω, L.V ω, L.A ω)) :=
  v873289.w169304 L j hj

theorem w541602 : w369767 fun ω => (L.v163401 S.r ω, L.V ω, L.A ω) :=
  v949032.w541602 L

end w673210

end w920300.v349236.w785909
