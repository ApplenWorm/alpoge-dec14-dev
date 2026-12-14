import P.M47487
import P.M00685

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace w675311.w776185
namespace v511044
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem v777704 {P : V → Prop} (h0 : P G.w819849) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (w942729 : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => w942729 c a⟩ h0 he).ge Submodule.mem_top

theorem v494659 (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.w076431 A ξ) u

theorem w140793 (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.w070244 ξ X) u)

theorem w221971 (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.w221971 ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.w819849 = T G.w819849) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (v777704 G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem v562041 (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.w586915, G.w657634, G.w657634, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [w140793, map_sub, map_smul, v494659, v494659, w140793, h]
    rfl

def v489123 {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.w819849

theorem w530569 (ξ : Fin 0 → E n →L[ℝ] ℂ) : v489123 G ξ = G.w819849 := by
  rw [v489123, List.ofFn_zero]
  rfl

theorem w897260 {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : v489123 G ξ = G.e (ξ 0) (v489123 G fun j => ξ j.succ) := by
  rw [v489123, List.ofFn_succ]
  rfl

theorem w732134 (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (v489123 G ξ) = v489123 G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [w530569, w530569, G.w586915]
  | succ m ih => exact fun ξ => by rw [w897260, w897260, v494659, ih]

theorem w758098 {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    v489123 G ζ = C.det • v489123 G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (v365672 G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.w221971 x x))) ξ C) G.w819849

theorem w237730 (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = v489123 G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = v489123 G ξ})
    (Submodule.subset_span ⟨0, 0, (w530569 G _).symm⟩) fun ζ v w573381 => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = v489123 G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = v489123 G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (w897260 G (Fin.cons ζ ξ)).symm⟩)
  exact le w573381

theorem w819849 (A : E n →L[ℝ] E n) (v : V) : G.q G.w819849 (G.Γ A v) = (A.det : ℝ) * G.q G.w819849 v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := v757872 (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (v489123 G ξ)) = (r : ℂ) • v489123 G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [w530569, G.w657634]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [w897260]
      simp only [w140793, map_sub, map_smul, fun k => w221971 G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.w819849 (v489123 G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.w819849) (num r ξ)
    have b : ∀ k u, G.q G.w819849 (G.e (η k) (G.i (X k) u)) = G.q G.w819849 u := fun k u => by
      have c := G.w168633 (X k) G.w819849 (G.e (η k) u)
      rw [G.w657634, map_zero, ContinuousLinearMap.zero_apply, w140793, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.w819849).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.w819849).toLinearMap) ?_ (w237730 G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.w819849 (G.Γ A (v489123 G ξ)) = (A.det : ℝ) * G.q G.w819849 (v489123 G ξ)
  rw [w732134]
  by_cases e : r = m
  · subst e
    rw [w758098 G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, w758098 G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem v908891 (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine v777704 G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.w586915, w819849]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [v494659, G.w745872, G.w745872, ← a, v494659]
    rfl

end v511044

open v511044 in
theorem w200102 : w175199 → w306521 := by
  intro w446746 n V _ _ _ G
  refine ⟨ext G (G.w586915 _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, v275329 _ fun u => ?_, v562041 G, v908891 G,
    fun A hA => ⟨(w732134 G A n w833574).trans (w758098 G w833574 _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((w446746 n).1 A hA).1,
      fun w => ?_, fun B g _ => (((w446746 n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [v494659, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.w586915, G.w586915, G.w586915]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [v494659, v494659, v494659, h]
    rfl
  · refine v777704 G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.w586915]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [v494659]
      exact v791119 G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((w446746 n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [w451715.w136914, w451715.w136914, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, v562041, v562041]

end w675311.w776185
