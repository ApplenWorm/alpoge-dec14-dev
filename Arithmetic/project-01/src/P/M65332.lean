import P.M32608
import P.M21504
import P.M56365
import P.M35207

set_option autoImplicit false
namespace w803620.w669288
open Submodule Set
open scoped Pointwise

theorem w678040 {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    v778588 (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * w740347.w196953.v511422 D (Sum.elim t fun b => f (some b) / f none) :=
  (w999414 (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (w325159 (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem v233583 : w803620.w369628 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d w457948 ha hm hq w513829 hN _ hl H
  obtain ⟨C₀, h₀⟩ := w740347.w196953.w023119 p k Ω _ _ _ hp f₀
  have w683317 := w740347.w196953.w683317 p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : w467740 Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * w850611 Ω (D <| .inr ·) x * v657442 Ω x := by
    rw [w467740, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * w850611 Ω (D <| .inr ·) x * v657442 Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => v778588 (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases w579066 : v778588 (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ w579066) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, w188036⟩ := H I w579066
  have n0 : (x ∘ I) none ≠ 0 := w083681 (fun a => D (.inr a)) (x ∘ I) w579066
  have w784294 := w678040 (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', w164545⟩ := w683317 _ hC (right_ne_zero_of_mul fun z => w579066 (w784294.trans z))
  have w790841 : ∀ i, x i ∈ v657442 Ω x := fun i => subset_span ⟨i, rfl⟩
  have w130284 := w457948.cert
  rw [add_assoc] at w130284
  exact v537254 hC'.lin (w740347.w196953.w392675 h₀ hC') hC.lin (top (w740347.w196953.w392675 h₀ hC)) w164545 w130284 ha hm eq w513829 hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => w790841 _) (w790841 i)
    (subset_span ⟨I, rfl⟩) w784294 lt md' P0 hP w188036
end w803620.w669288
