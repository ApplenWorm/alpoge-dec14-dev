import P.M45289
import P.M22110
set_option autoImplicit false

namespace w675311.E
open w341306 w341306.w618655 w341306.w618655.w534748
namespace v952115
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {p q m : ℕ}

theorem nz {α : Type} (t : α → K) : (fun a => φ (t a)) = 0 ↔ t = 0 :=
  ⟨fun h => _root_.funext fun a => (map_eq_zero φ).1 (congrFun h a),
    fun h => _root_.funext fun a => (congrArg φ (congrFun h a)).trans (map_zero φ)⟩

theorem w136914 (x : K) : w439204 (φ x) = φ (w439204 x) := by
  unfold w439204
  by_cases h : x = 0
  · rw [if_pos h, if_pos ((map_eq_zero φ).2 h), map_one]
  · rw [if_neg h, if_neg ((map_ne_zero φ).2 h), map_inv₀]

theorem w802905 (t : Fin p → K) (x : K) : w407273 (fun a => φ (t a)) (φ x) = φ (w407273 t x) := by
  unfold w407273
  by_cases h : t = 0
  · rw [if_pos h, if_pos ((nz φ t).2 h), map_one]
  · rw [if_neg h, if_neg fun u => h ((nz φ t).1 u)]

theorem v357555 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (u : Option (Fin p) × (Fin m → Fin q)) :
    w439204 (u.1.elim 1 (φ ∘ τ) * w668941 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)) =
      φ (w439204 (u.1.elim 1 τ * w668941 π (t ∘ u.2))) := by
  have a : u.1.elim 1 (φ ∘ τ) = φ (u.1.elim 1 τ) := by
    cases u.1 with
    | none => exact (map_one φ).symm
    | some i => rfl
  have b : w668941 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2) = φ (w668941 π (t ∘ u.2)) := by
    simp only [w668941, map_sum, map_mul, map_prod, Function.comp_apply]
  rw [a, b, ← map_mul, w136914]

theorem e2 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (z : Fin q → K)
    (k : Option (Fin p) × (Fin m → Fin q) ⊕ Fin q ⊕ Fin q) :
    Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) =>
        w439204 (u.1.elim 1 (φ ∘ τ) * w668941 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => w407273 (fun a => φ (t (l.elim id id) a)) (l.elim (fun l => φ (z l)) fun l => (φ (z l))⁻¹)) k =
    φ (Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => w439204 (u.1.elim 1 τ * w668941 π (t ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => w407273 (t (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) k) := by
  rcases k with u | l | l
  · exact v357555 φ τ π t u
  · exact w802905 φ (t l) (z l)
  · exact (congrArg (w407273 fun a => φ (t l a)) (map_inv₀ φ (z l)).symm).trans (w802905 φ (t l) (z l)⁻¹)

theorem w694113 (t v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ l, φ (t l) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ l, t l * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, map_sum, apply_ite φ, map_one, map_zero]
  simp only [map_mul, map_div₀]

end v952115
open v952115

theorem w887890 : v119115 → w990209 → w140877 := by
  intro _ _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨k, w265582, q, lq, c, lc, m, lm, f, w005195, z', v', t', π', h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩ => ?_, ?_⟩
  · choose ξ hξ using fun i => w447429 φ (w911673 i).2
    obtain rfl : φ ∘ ξ = w005195 := _root_.funext hξ
    choose π hπ using fun I => w447429 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => w447429 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h l a => w447429 φ ((h7 l).2.2.2 h a)
    obtain rfl : (fun h l a => φ (t h l a)) = t' := _root_.funext fun h => _root_.funext fun l => _root_.funext (ht h l)
    choose v w573381 using fun l i => w640062 φ (u := z l) (h7 l).2.2.1 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (w573381 l)
    obtain rfl : φ ∘ ξ ∘ f = τ' := h3.symm
    exact ⟨ξ ∘ f, rfl, k, w265582, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, (w187008 φ).1 h1, h2, rfl, fun u => h4 ((nz φ π).2 u),
      fun I => (w972899 φ).1 (h5 I), fun i => ⟨n0.1 (w911673 i).1, (w972899 φ).1 (w911673 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (w972899 φ).1 (h7 l).2.1, (v485831 φ).1 (h7 l).2.2.1, fun h a => (w972899 φ).1 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (w694113 φ (fun l => t h l a) (fun l => v l i) z _).1 (w376869 h a i),
      (w511153 φ (fun _ => (map_zero φ).symm) (fun j => v357555 φ (ξ ∘ f) π (t j)) fun _ _ => (map_zero φ).symm).1 w004267,
      (w511153 φ (fun _ => rfl) (fun j => e2 φ (ξ ∘ f) π (t j) z) fun _ _ => (map_zero φ).symm).1 w754179⟩
  · rintro ⟨τ, rfl, k, w265582, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩
    exact ⟨k, w265582, q, lq, c, lc, m, lm, f, φ ∘ ξ, fun l => φ (z l), fun l i => φ (v l i), fun h l a => φ (t h l a),
      fun I => φ (π I), (w187008 φ).2 h1, h2, congrArg (φ ∘ ·) h3, fun u => h4 ((nz φ π).1 u), fun I => (w972899 φ).2 (h5 I),
      fun i => ⟨n0.2 (w911673 i).1, (w972899 φ).2 (w911673 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (w972899 φ).2 (h7 l).2.1, (v485831 φ).2 (h7 l).2.2.1, fun h a => (w972899 φ).2 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (w694113 φ (fun l => t h l a) (fun l => v l i) z _).2 (w376869 h a i),
      (w511153 φ (fun _ => (map_zero φ).symm) (fun j => v357555 φ τ π (t j)) fun _ _ => (map_zero φ).symm).2 w004267,
      (w511153 φ (fun _ => rfl) (fun j => e2 φ τ π (t j) z) fun _ _ => (map_zero φ).symm).2 w754179⟩

end w675311.E
