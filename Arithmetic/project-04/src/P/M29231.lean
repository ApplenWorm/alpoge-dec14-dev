module
public import P.M27743

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655

theorem w111388 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.w743066 f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        w440010 P.x y → ¬ w536890 e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.w372658 y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.w983143 m k U d ε err := by
  classical
  obtain ⟨U, w908310, hU⟩ := w359627 P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.w548865 i⟩
  have w107972 (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have w239453 : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, w908310⟩ • fun i => φ ⟨f i, U.w339672 i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [w107972, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (w068481 P U φ) (hU F φ).2
  rwa [w239453, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end w439130.w056610.w659653
