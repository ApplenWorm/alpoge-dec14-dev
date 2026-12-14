import P.M75688
import P.M76701
import P.M37084

namespace w595962.v531393

open w807688 NumberField w814108 w826873 w588922 Height

def w166684 (H : ℕ) : ℕ := ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def w385343 (b n E : ℕ) : ℕ :=
  let Y := w352827 E * (w871670 b n * (w871670 b n).factorial + w871670 b n + 1)
  w404639 ((w166684 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def w194263 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (w332908 (t * t)).factorial * (w332908 (t * t)).factorial

def w179816 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * w532063 (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def w157836 (t : ℕ) : ℕ := (w382235 (w179816 t)).factorial * t.factorial * t.factorial

def w249687 (t : ℕ) : ℕ := w157836 (t + (16 ^ t) ^ t * 16)

def w657636 (b S : ℕ) : ℕ := w249687 (w194263 (S + 16 * b) + 2 * b)

def w081561 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def w591203 (t : ℕ) : ℕ := w081561 (w527513 t) + t * t

def w710886 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def w090824 (n : ℕ) : ℕ := 3 ^ (w710886 (n + 8) + n)

def w254969 (b S k : ℕ) : ℕ :=
  w090824 (w422190 (b + 8 + k.factorial) + S + (9 * b + (w591203 (S + 16 * b + k)).factorial))

def w334599 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (w352827 D * (n * n.factorial + n + 1)) + (w032286 (b + t) +
    3 ^ (w352827 (w032286 (b + t)) * (n * n.factorial + n + 1))) + (w254969 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + w710886 B

def w866604 (b n S : ℕ) : ℕ := w419404 b n (w657636 b S).factorial
  (w334599 b n S (w660788 b (w657636 b S).factorial))

def w966917 (b n S : ℕ) : ℕ :=
  let k := (w657636 b S).factorial
  let B := w334599 b n S (w660788 b k)
  let D := w419404 b n k B + n * B * (2 * w660788 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def w254775 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := w422190 (b + 8 * w586307 g + k.factorial) + w254969 b S k + (g + g + 1 + 8 * w586307 g)
  w015496 g (8 * w586307 g) (3 ^ (w710886 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def w596692 (n : ℕ) : ℕ := w166684 (w168538 n) * n ^ w166684 (w168538 n)

def v487260 (b n S : ℕ) : ℕ :=
  w254775 b S (w657636 b S) * w596692 (3 ^ (2 * b * (2 * b)) + n + 3)

structure v992012 (b n S : ℕ) : Prop where
  w692453 : w418149 b n fun F => ∀ χ, w063272 χ →
    ∃ P, w223412 F.complex P (w657636 b S).factorial ∧ ∀ s, w403993 (F.law s) (χ s) P P
  equations : ∀ (K : w870640) [NumberField K] (A : w589644 K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    w205631 b n A → w811898 (w866604 b n S) (logHeight₁ · ≤ w866604 b n S) A
  w159529 : ∀ (K : w870640) [NumberField K] (A : w589644 K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → w205631 b n A →
      ∃ m, ∃ c : w838412 (dim A) (w657636 b S).factorial m,
        c.v225906 K n ∧ c.v721114 (w966917 b n S) ∧ c.w012522 A
  classes : ∀ g ≤ b, w574526 g (min b n) n (v487260 b n S)

def w758393 : Prop :=
  ∀ e C, w313156.w299671 e C → ∀ b n E, w072227 e C b ≤ E → v992012 b n (w385343 b n E)

end w595962.v531393
