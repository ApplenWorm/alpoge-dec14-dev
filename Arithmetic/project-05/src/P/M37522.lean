module
public import P.M14854
public import P.M70993

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def w034303 {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    w421540 r B → F :=
  w553900 (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (w809924 θ qs))

structure w870827 (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : v963597 k r
  w134389 : Z.o = o
  T : Finset (w421540 r B)
  w528699 : w421540 r B → MvPolynomial (w421540 r B) ℤ
  m : ℕ
  w206267 : m ≤ (w762873 (w441508 G))^[Fintype.card (w421540 r B)] m₀
  w400744 : m₀ ≤ m
  w102315 : T ⊆ w005433 o
  keep : ∀ i ∉ w005433 o, w528699 i = w363168 μ qs e o i
  etale : w991101 T w528699 (w034303 θ qs e z o)
  bounded : ∀ i ∉ T, v992012 m (w528699 i)
  w958032 : ¬ w536890 (w441508 G m) fun t : T => w034303 (B := B) θ qs e z o t.1
  w : w421540 r B → Z.K
  w341829 : ∀ l, w (w421540.v724479 l) = Z.ξ l
  w465335 : w w421540.v384309 = algebraMap k Z.K θ
  spec : w440010 w (w034303 θ qs e z o)
  rel : ∀ i ∉ T, aeval w (w528699 i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, w854558 (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.w133511 (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : w439130.V.v294081 Z.K F,
      Z.w794513 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = w034303 θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (w473844 : w870827 G θ ρ μ qs e z o B m₀)

theorem w870827.w515886 {i : w421540 r B} (hi : i ∉ w005433 o) :
    aeval w473844.w (w363168 μ qs e o i) = 0 := by
  rw [← w473844.keep i hi]
  exact w473844.rel i fun h => hi (w473844.w102315 h)

theorem w870827.w197162 (l : Fin (r + 1)) (b : B) :
    w473844.w (w421540.v687809 l b) * w473844.Z.ξ b = w473844.Z.ξ l := by
  have h := w473844.w515886 (i := w421540.v687809 l b)
    (by simp [w005433, w421540.v687809, w421540.v724479])
  simp only [w363168, w421540.v687809, map_sub, map_mul, aeval_X] at h
  rw [← w473844.w341829, ← w473844.w341829]
  exact sub_eq_zero.mp h

theorem w870827.w918033 (l : Fin (r + 1)) (b : B) :
    w473844.w (w421540.shift l b) = 1 + w473844.w (w421540.v687809 l b) := by
  have h := w473844.w515886 (i := w421540.shift l b)
    (by simp [w005433, w421540.shift, w421540.v724479])
  simp only [w363168, w421540.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem w870827.w294728 (b : B) :
    w473844.w (w421540.v589447 b) * w473844.Z.ξ b ^ e = aeval w473844.Z.ξ (w809924 θ qs) := by
  have h := w473844.w515886 (i := w421540.v589447 b)
    (by simp [w005433, w421540.v589447, w421540.v724479])
  simp only [w363168, w421540.v589447, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, w806740, w473844.w465335] at h
  simp only [w473844.w341829] at h
  rw [w904455]
  exact h

theorem w870827.w977249 : w473844.Z.ξ o = 1 :=
  (congrArg w473844.Z.ξ w473844.w134389).symm.trans w473844.Z.one

theorem w870827.w924029 (b : B) : w473844.Z.ξ b ≠ 0 := by
  have h := w473844.w197162 o b
  rw [w473844.w977249] at h
  exact right_ne_zero_of_mul_eq_one h

theorem w870827.w293364 : Fintype.card w473844.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card w473844.w102315).trans (Finset.card_image_le.trans ?_)
  simp

theorem w870827.w804391 : w473844.Z.n ≤ r := by
  have h := Fintype.card_congr w473844.free
  rw [Fintype.card_fin] at h
  exact h ▸ w473844.w293364

end Relations

end w618655

end w387988.w607049
