module

public import P.M95856
public import P.M32793
public import P.M09919

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L)

def w059872 (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def w811641 (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.w196953 ^ k * V.1, V.2 - k * E.m₁)

def w582732 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.w059872 V then f (E.w811641 V k).1 (E.w811641 V k).2 else 0

open Classical in
def w242356 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.w582732 f V k' = 0 then E.w368455 (E.w811641 V k).2 / E.P else E.w368455 (E.w811641 V k).2

def w784329 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  v349236.v601317.v754757 (E.w059872 V) (E.w582732 f V) (E.w242356 f V)

def w726304 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  v349236.v601317.w066827 (E.w059872 V) (E.w582732 f V) (E.w242356 f V) (E.g.β / E.sc.T) k

def w755153 {ι : Type} [Fintype ι] (f : ι → w263970 L) : w263970 L := fun τ j => ∑ a, f a τ j

structure w745515 {ι : Type} [Fintype ι] (f : ι → w263970 L) (n m F : ℕ) (Λ : ℝ) : Prop where
  w098468 : 1 ≤ n
  n_le_m : n ≤ m
  w768334 : F ≤ m
  w032480 : (m : ℝ) ≤ E.Z
  w206267 : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  w882822 : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.w646443
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  w259086 : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.w889942 x = E.w889942 y → x = y
  w233219 : ∀ V, E.w454603 (w755153 f) V ≤ F
  w418468 : ∀ a τ j, f a τ j ≠ 0 → E.w368455 (j + 1) ≤ Λ
  w278038 : (F : ℝ) * Λ / E.P ≤ E.A
  w715459 : 0 ≤ Λ

def w134352 (i : ℕ) : ℕ := (E.w646443 - 1 - i) / E.m₁

end w920300.w541013

end
