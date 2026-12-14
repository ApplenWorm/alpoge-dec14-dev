import P.M94421
import P.M27544

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

namespace w833188
open w490561

theorem v761929 {Φ : w903946} {y : Φ.X} (h : Φ.v412393 y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ w461946 y ∧ w012146 y Φ.s u ∧ w012146 y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, w198004⟩ := h
  obtain ⟨u, u1, w780697, j, w991243⟩ := Φ.presentation y
  have w145921 := ((w273237 w519636 Φ.tow945100).2.2 _).2.2 h'
  have un := w262505 w198004 w145921
  have up : w784698 y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.v222264 y ^ Φ.k * Φ.r j) := fun j => by
    have := w145921.1
    simp only [w945100.v222264, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (w780697 j), j, eq j ▸ w262505 up w991243⟩

end w833188

open w490561 in
theorem w504674 (_ : w230568) : v633830 := by
  intro K Ω _ _ _ _ Φ δ S L d μ w573381 hd
  obtain ⟨f670928, fa⟩ := w106320 w519636 L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, w573381 v⟩, rfl⟩
  obtain ⟨un, w161593⟩ := (w519636.w253152 _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un w161593
  have up : ∀ {f z}, v230335 q f z → v230335 S.q f z := fun v => (w161593 _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, w747348, j, w583709⟩ := w833188.v761929 (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (w747348 i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (v050325 (ha i)).2 a2
  have w277002 : (b j : Ω) ≠ 0 := by simpa using (v050325 (hb j)).2 w583709
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.w369831
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => w277002 (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end w439130.v240138.w478512
