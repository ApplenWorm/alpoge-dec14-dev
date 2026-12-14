import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

namespace w490561

theorem v453672 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : v146281 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem v915263 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : v146281 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem v584265 (h : v230335 q f a) (h' : v230335 q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (w519636.w253152 _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ w461946 (v586620 q)) : ∃ a, v230335 q f a := by
  obtain ⟨φ, f1, -⟩ := (w519636.w253152 _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem v509008 (h : v230335 q f a) : f ∈ w461946 (v586620 q) := by
  obtain ⟨φ, f1, -⟩ := (w519636.w253152 _ _ q).1
  exact ((f1 _ _).1 h).1

theorem v050325 (h : v230335 q f a) : a ≠ 0 ↔ w784698 (v586620 q) f := by
  obtain ⟨φ, f1, f2⟩ := (w519636.w253152 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : v230335 q f a) (h' : v230335 q g b) : v230335 q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (w519636.w253152 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : v230335 q f a) (h' : v230335 q g b) : v230335 q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (w519636.w253152 _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem v122109 : v230335 q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (w519636.w253152 _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : v230335 q f a) (n : ℕ) : v230335 q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using v122109
  | succ n ih => simpa [pow_succ] using mul ih h

theorem v308409 (h : v230335 q f a) (h0 : a ≠ 0) : v230335 q f⁻¹ a⁻¹ := by
  obtain ⟨w085608, -, m⟩ := (v050325 h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ w085608] at this
  rwa [← eq_inv_of_mul_eq_one_right (v584265 this v122109)]

variable {y z : X}

theorem w262505 (h : w784698 y f) (h' : w784698 y g) : w784698 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem w393052 (h : w784698 y f) : w784698 y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem w553023 (s : z ⤳ y) (h : w784698 y f) : w784698 z f :=
  ⟨h.1, (w519636.w546907 X).2.1 y z s h.2.1, (w519636.w546907 X).2.1 y z s h.2.2⟩

end w490561

end w439130.v240138.w478512
