import P.M90018
import P.M87450

set_option autoImplicit false
noncomputable section
namespace w872523.P.w515290
open Matrix
open w810138 (w613553)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem v376252 {I : Type} [Fintype I] {f : I → Matrix α (w613553 h) ℚ} {S : Matrix (w613553 g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem v957874 {W : w810138.w300491 h} (s : W ∈ w810138.w499241 h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (w613553 h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : w613553 h → ℚ,
      (P *ᵥ fun i => ((v930430 ℚ f *ᵥ x) i : ℂ)) = N *ᵥ w810138.w805591 W *ᵥ fun i => ((D • x) i : ℂ)) :
    v930430 ℝ f * -w810138.w040329 W = j * v930430 ℝ f := by
  have a : P * v930430 ℂ f = (D : ℂ) • (N * w810138.w805591 W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : w613553 h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (v930430 ℝ f).map Complex.ofReal = v930430 ℂ f := by ext; simp
  have b : P * (v930430 ℝ f * -w810138.w040329 W).map Complex.ofReal = P * (j * v930430 ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      w881317 s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (v930430 ℝ f * -w810138.w040329 W) p q) (a₂ := fun p => (j * v930430 ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem v796793 {f : Matrix α (w613553 h) ℤ} {ρ : Matrix α α w603599} {U : w810138.v460876 h w603599} {u : ℕ → w810138.v460876 h ℤ}
    (e : ∀ N : ℕ+, w293067 N U = v930430 (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : w613553 h → ℤ),
      w293067 N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    v930430 w603599 f * U = ρ * v930430 w603599 f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [w293067, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (w210557 : w023956) {σ} {W : w810138.w300491 h} {u} (mk : w810138.w180751 σ W W u) :
    ∃ U : w810138.v460876 h w603599, ∀ N : ℕ+, w293067 N U = v930430 (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (w210557.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.w555095 N N' N'.2 d a b)

end w872523.P.w515290
