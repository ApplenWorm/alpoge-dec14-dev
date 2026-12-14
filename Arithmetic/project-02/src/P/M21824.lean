import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open w285463 w285463.v861911 w285463.v296206

namespace w919802
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem v584265 (h : v230335 q f a) (h' : v230335 q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (w519636.w253152 X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ w461946 (v586620 q)) : ∃ a, v230335 q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : v230335 q f a) (h' : v230335 q g b) : v230335 q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : v230335 q f a) (n : ℕ) : v230335 q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem v122109 : v230335 q 1 1 := ⟨1, map_one _, map_one _⟩

theorem v050325 (h : v230335 q f a) : a ≠ 0 ↔ w784698 (v586620 q) f := by
  obtain ⟨φ, e, u⟩ := (w519636.w253152 X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem v308409 (h : v230335 q f a) (h0 : a ≠ 0) : v230335 q f⁻¹ a⁻¹ := by
  have u := (v050325 h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (v584265 this v122109)]

theorem le (h : x ⤳ y) : w461946 y ≤ w461946 x := (w519636.w546907 X).2.1 y x h

theorem w841299 (h : x ⤳ y) (u : w784698 y f) : w784698 x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem v231634 (h : w784698 y f) (h' : w784698 y g) : w784698 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem w457840 (h : w784698 y f) : w784698 y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem v215511 {c : X → X.functionField} (h : w538774 c) (s : x ⤳ y) : w784698 x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem w248437 {c : X → X.functionField} (h : w538774 c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem v511997 (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem v049065 (h : ∃ z ∈ U, v230335 q f z) (v : v230335 q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact v584265 e v ▸ m

theorem w401672 (n : w623087 q U y) (u : w784698 y f) (v : v230335 q f a) : U.valuation a = 1 :=
  have h := (v050325 v).2 (w841299 n.1 u)
  v511997 h (v049065 (n.2 _ u.2.1) v) (v049065 (n.2 _ u.2.2) (v308409 v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : v586620 q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, v230335 q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((w519636.w660601 X O L).1 q).1 h
  exact ⟨ρ, fun s => ((w519636.w253152 X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem w727006 : w088648 := w273237 w519636

variable {K : Type} [Field K] [Algebra K L] {Φ : w903946} {d : Derivation K L L} (S : v886155 Φ d)

theorem v903378 (h : v542217 U) : ∃ y, w623087 S.q U y :=
  w519636.w953076 Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem v500581 : ∃ f ∈ w461946 (v586620 S.q), ∃ e, Φ.v494048 (Φ.v222264 (v586620 S.q)) f e ∧ w784698 (v586620 S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((w727006 Φ.tow945100).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (v586620 S.q), s.trans ?_, v231634 u v⟩
  rw [w945100.v222264, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.w029298 γ) (n : w623087 S.q U y) : S.v074912 U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem v739766 (g : S.w029298 γ) (n : v586620 S.q ⤳ y) {f e : Φ.K} (s : Φ.v494048 (Φ.v222264 y) f e) (h : v230335 S.q f a)
    (h' : v230335 S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end w919802
end w439130.v240138.w478512
