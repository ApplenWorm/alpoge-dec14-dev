module

public import P.M22030
public import P.M27058

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909

open w357961 w357961.w080701 w883580.Field

structure w923560 where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  w245590 : ℕ
  w538069 : 2 ≤ P
  w030100 : 0 < w
  w879364 : 1 ≤ r
  w425351 : 0 < w245590

namespace w923560

variable (S : w923560)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def w997774 (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def w211167 : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance w532045 : NeZero S.P := ⟨by have := S.w538069; omega⟩

instance w258952 : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.w030100).ne'⟩

instance w762296 (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance w627441 (j : ℕ) : NeZero (S.w997774 j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.w030100) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance w090730 : NeZero S.w211167 := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance w841133 : NeZero S.w245590 := ⟨S.w425351.ne'⟩

instance w068182 (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end w923560

variable {D : Type} [Fintype D] [DecidableEq D]

structure w673210 (S : w923560) (D : Type) [Fintype D] [DecidableEq D] where
  w110366 : w131897 → w778835 D S.Ω
  V : w131897 → w778835 D S.w211167
  A : w131897 → (j : Fin S.r) → w778835 D (S.N (j + 1))
  U : w131897 → Fin S.r → w778835 D S.w245590
  w405995 : w369767 fun ω => (w110366 ω, V ω, A ω, U ω)

def w249855 (q : ℕ) {n : ℕ} (x : w778835 D n) : w778835 D q := fun c => (((x c).val : ℕ) : ZMod q)

def w967518 (P m : ℕ) {n : ℕ} (x : w778835 D n) : w778835 D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def w524161 (j : ℕ) : ℤ := (-1) ^ j

def v219170 (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace w673210

variable {S : w923560} (L : w673210 S D)

def w627666 (j : ℕ) (ω : w131897) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → w131897 → D → ℤ
  | 0 => fun ω c => ((L.w110366 ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - v219170 S.P j (L.w627666 j ω c) (T j ω c)) / S.P

def X (j : ℕ) : w131897 → w778835 D (S.N j) := fun ω c => ((L.w627666 j ω c + w524161 j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : w131897 → w778835 D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : w131897 → w778835 D S.P := fun ω c => ((L.w627666 j ω c + w524161 j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : w131897 → w778835 D (S.w997774 j) := fun ω c => ((L.w627666 j ω c / S.P + L.w627666 (j + 1) ω c : ℤ) : ZMod (S.w997774 j))

def v163401 (k : ℕ) : w131897 → w778835 D (S.P ^ k) := fun ω => w249855 (S.P ^ k) (L.w110366 ω)

end w673210

end w920300.v349236.w785909
