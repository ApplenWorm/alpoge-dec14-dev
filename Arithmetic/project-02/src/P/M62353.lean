import P.M44538

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206
open w778584

namespace w179806

theorem w442916 {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : w285463 K} (i : C.X ⟶ X) (x : C.v294081)
    {O : ValuationSubring C.field} (hO : O.toSubring = w461946 x.v903378) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : v720516 (x.1 ≫ i) s a) (h₀ : v720516 (w470903 C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : w781595 O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, v230335 (w470903 C.X ≫ i) (u * s j) α ∧ v230335 x.1 α (a j) := fun j => by
    have e : v586620 (x.1 ≫ i) = i x.v903378 := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ w461946 (i x.v903378) := e ▸ v509008 (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (w519636.w513425 C.X X i).2 x.v903378 _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα w573381 using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((v050325 (w573381 j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (w519636.w373764 X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((w519636.w018069 K C _ O hO).1 _).1 (((w519636.w207791 K C).2.2 x _ _).1 (w573381 j))

theorem v992182 {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : w903946} {d : Derivation K L L} (S : v886155 Φ d) :
    (∃ A₀ c, v720516 S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, v720516 S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, w012213⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (v586620 S.q)
  obtain ⟨α, hα, i₀, hi⟩ := v761929 hs
  obtain ⟨β, hβ, j₀, hj⟩ := v761929 hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', w681963⟩ := ex w012213.2.1
  have w884060 := ((w273237 w519636 Φ.tow945100).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex w884060.2.1
  have e0 := (v050325 w681963).2 w012213
  have w586492 := (v050325 hg').2 w884060
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul w681963 hg') Φ.k) (hβ j) using 1
    have := w884060.1
    simp only [w945100.v222264, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.w369831
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 w586492)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have w570428 := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 w570428)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 w586492)))]
    linear_combination key i₁ j

end w179806
open w179806

theorem w706550 (_h : w034607) : v669850 := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := v992182 S
  rw [hq] at h1 h3
  exact ⟨w442916 φ.i x hO ha h1 c h2, w442916 φ.i x hO hb h3 c' h4⟩

end w439130.v240138.w478512
