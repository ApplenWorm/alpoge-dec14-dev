import P.M17918
import P.M54911
set_option autoImplicit false

namespace w675311.C
open w341306 w341306.w618655 w341306.w618655.w534748 w675311.E w675311.E.v952115
namespace v952115
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem w907023 (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    v665085 k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ v665085 k y τ π z Ξ t := by
  have a : ∀ h u, v382616 (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (v382616 τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨v357555 φ τ π (t h), fun u => w136914 φ (Ξ h u)⟩
  have b : ∀ s x : K, w407273 ![φ s] (φ x) = φ (w407273 ![s] x) := fun s x => (congrArg (w407273 · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (w802905 φ ![s] x)
  exact and_congr (w511153 φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (w511153 φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (w407273 ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem v294300 (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end v952115
open v952115

theorem w087768 : w725441 → w276790 := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', w264715, t', π', h1, h4, h5, w911673, h7, w376869, w004267⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => w447429 φ (w911673 i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => w447429 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => w447429 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => w447429 φ ((w376869 h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ w943557 using fun h u => w447429 φ ((w376869 h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = w264715 := _root_.funext fun h => _root_.funext (w943557 h)
    choose v w573381 using fun l i => w640062 φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (w573381 l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (w187008 φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (w972899 φ).1 (h5 I), fun i => ⟨n0.1 (w911673 i).1, (w972899 φ).1 (w911673 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (w972899 φ).1 (h7 l).2.1, (v485831 φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (w972899 φ).1 ((w376869 h).1 u), fun a i => ⟨(w972899 φ).1 ((w376869 h).2 a i).1,
        (v294300 φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((w376869 h).2 a i).2⟩⟩, (w907023 φ y τ π z Ξ t).1 w004267⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, w911673, h7, w376869, w004267⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (w187008 φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (w972899 φ).2 (h5 I), fun i => ⟨n0.2 (w911673 i).1, (w972899 φ).2 (w911673 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (w972899 φ).2 (h7 l).2.1, (v485831 φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (w972899 φ).2 ((w376869 h).1 u), fun a i => ⟨(w972899 φ).2 ((w376869 h).2 a i).1,
        (v294300 φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((w376869 h).2 a i).2⟩⟩, (w907023 φ y τ π z Ξ t).2 w004267⟩

end w675311.C
