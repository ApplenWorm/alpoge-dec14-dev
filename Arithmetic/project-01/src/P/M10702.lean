import P.M56085
import P.M21504
import P.M56365
import P.M35207
import P.M84326

set_option autoImplicit false
namespace w803620.w852492
open Submodule Set w803620.w669288
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (w392675 : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (w656865 : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (w164545 : ∀ g, C₁ (g * ω) = C g * ω) (w579066 : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, w656865, ← smul_mul_assoc, w164545, w204568, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (w466488 l m b)), top w392675, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ w579066]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact v187697 lin w392675 _ (fun b => γ b + (q - β b)) b (w334371 (w466488 l m' b) (w466488 l m b) hb)

theorem w693814 : w803620.w121741 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J w156992 tr d0 m0 ha hq w513829 hl H
  obtain ⟨C₀, h₀⟩ := w740347.w196953.w023119 p k Ω _ _ _ hp f₀
  have w683317 := w740347.w196953.w683317 p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, w814753⟩ := w156992
  have E : span Ω {θ ^ a} * v657442 Ω s * v657442 Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((v657442 Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ w814753)
  have w790841 : ∀ {z}, z ∈ range x → z ∈ v657442 Ω x := fun z => subset_span z
  have w069996 : span Ω {θ} * v657442 Ω x ≤ v657442 Ω s ^ c := by
    rw [v657442, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, w125775, w470490, o, s0, w097175, w430807⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, w717005⟩ := H i
  have w784294 : w740347.w196953.v511422 D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    w325159 (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have w579066 := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (w430807.symm.trans_ne s0)))).1
  obtain ⟨C', hC', w164545⟩ := w683317 _ hC (w784294.trans_ne w579066)
  rw [w784294] at w164545
  have w597002 : X i ^ l * ∏ j, e i j ∈ v657442 Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => w790841 (w470490 j)
  have w239445 : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (w466488 lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (w493449 w069996 d0 m0 ha eq w513829 hl hB hA (subset_span ⟨z, rfl⟩) (w790841 w125775) w597002 (w790841 (w097175 z)) mv s0 w430807 w239445 w717005), fun c =>
    (val hC'.lin (w740347.w196953.w392675 h₀ hC') hC.lin w164545 w579066 lt mγ _ c).trans (congrArg (· * _) (top (w740347.w196953.w392675 h₀ hC) c).symm)⟩
end w803620.w852492
