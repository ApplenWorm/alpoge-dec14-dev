module
public import P.M96923
import P.M42316
import P.M99451

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def v957874 (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem w591182 (v : Fin 3) : (v957874 K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem w819847 (G' : ℕ) : ((v957874 K 1 * v957874 K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((w591182 (K := K) 1).mul (w591182 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem w382262 {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (w573381 : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (v957874 K 1 * v957874 K 2) ^ G' = h * q₁ + v957874 K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl w573381
  · exact w360855.w088942 h0 hh h1 h2
  · exact w360855.w542028 h0 hh h1 h2

variable (p K m) in
def w857780 (G' : ℕ) : v129527 K (w949607 (m + 1)) := v602423 p K m (w199037 p _ K ((v957874 K 1 * v957874 K 2) ^ G'))

theorem w313097 (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    w857780 p K m G' ∈ w271546 p _ K ω (τ * (2 * G')) := by
  have h := w360855.w173870 (p := p) (m := m) (w819847 (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem w272215 [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (w664217 p K z) (w857780 p K m G') ≠ 0 := by
  have w527694 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : w300491 p (Fin 7) K)).comp ((v159054 _ K (w664217 p K z)).comp ((v602423 p K m).comp (w199037 p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, w360855.w936081,
      w360855.w860778, w558381, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow w527694, add_zero]
  have w000881 : ev K _ (w664217 p K z) (w857780 p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((v957874 K 1 * v957874 K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, w649195, w300491.w117707, add_zero]
    rfl
  rw [w000881]
  have w922698 : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero w922698 hz2)

theorem w502769 [CharP K p] {v : Fin 3} (w573381 : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (v129527 K (w158898 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ w271546 p _ K 1 μ)
    (hc : w199037 p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ w271546 p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (v129527 K (w949607 (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ w271546 p _ K 1 (2 * G' + θ) → R ∈ w240864 p _ K (w502878 {4, 5, 6}) θ →
      R ∈ w271546 p _ K (w502878 {0, 1}) (4 * θ) → v602423 p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : v129527 K (w949607 (m + 1))} (hQ : Q ∈ w240864 p _ K 1 θ) :
    w857780 p K m G' * Q ∈ 𝒦 ⊔ (w935308 p K m v (3 * θ) ⊓ w722469 p _ K N) ⊔ (w518310 p _ K (w502878 {6}) g ⊓ w722469 p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := w382262 h0 hh w573381 h1 h2
  have hsplit : w857780 p K m G' * Q =
      v602423 p K m (w199037 p _ K h * w199037 p _ K q₁) * Q + v602423 p K m (w199037 p _ K (v957874 K v)) ^ G * (v602423 p K m (w199037 p _ K q₂) * Q) := by
    rw [w857780, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have w949034 : w199037 p _ K q₁ ∈ w271546 p (w158898 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (w952297 (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ w271546 p _ K 1 (δ : ℝ), x = P * A},
        v602423 p K m (x * w199037 p _ K q₁) * Q ∈ 𝒦 ⊔ (w935308 p K m v (3 * θ) ⊓ w722469 p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * w199037 p _ K q₁ ∈ w271546 p (w158898 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ w294710 hA w949034
        rw [mul_assoc]
        exact w360855.w666480 v (hμ hP) hA' (fun R hR₁ hR₂ w791105 => hK P hP R hR₁ hR₂ w791105) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have w645891 : v602423 p K m (w199037 p _ K q₂) ∈ w271546 p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      w360855.w173870 hq₂ le_rfl le_rfl
    have hW := w888703 w645891 hQ
    have w495959 : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := w360855.w346133 (m := m) v hg w495959 hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end w357961.w560388.w846893
