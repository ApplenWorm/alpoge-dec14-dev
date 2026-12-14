module
public import P.M31510
public import P.M20424

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w607049

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def w733522 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    rw [Algebra.smul_def, Derivation.leibniz, w262692, smul_zero, add_zero, smul_eq_mul,
      RingHom.id_apply, Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem w600588 {K : Type} [Field K] [CharZero K] [Algebra k K] (δ : Derivation ℚ K K) (y : K) :
    w733522 (k := k) δ y = δ y := rfl

theorem w473788.w132663 (ω : w473788 ρ) (w217862 : ω.v862333) (Z : v963597 k r) (w512847 : ω.w402805 Z.o Z.ξ) :
    Submodule.span Z.K (Set.range fun a i => Z.v489398 ω.w387973 a (Z.D i)) = ⊤ := by
  by_contra w713276
  obtain ⟨f, w029106, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr w713276)
  set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ w, f w = ∑ i, v i * w i := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
    intro u
    simp
  have w365541 : ∀ a, Z.v489398 ω.w387973 a (∑ i, v i • Z.D i) = 0 := by
    intro a
    have h : Z.v489398 ω.w387973 a (∑ i, v i • Z.D i) = f (fun i => Z.v489398 ω.w387973 a (Z.D i)) := by
      rw [hf]
      simp only [v963597.v489398, hδ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h]
    exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
  have w225853 := w217862 Z.K Z.o Z.ξ w512847 (w733522 (∑ i, v i • Z.D i)) fun a => w365541 a
  have w522544 : ∑ i, v i • Z.D i = 0 :=
    w444180 Z.ξ Z.adjoin _ fun l => w225853 l
  have w961853 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v w522544
  exact w029106 (LinearMap.ext fun w => by simp [hf, w961853])

theorem w473788.w123448 (ω : w473788 ρ) (w005232 : ω.v556251) (Z : v963597 k r) (w512847 : ω.w402805 Z.o Z.ξ)
    (a : Fin ω.g) (δ δ' : Derivation ℚ Z.K Z.K) :
    δ (Z.v489398 ω.w387973 a δ') - δ' (Z.v489398 ω.w387973 a δ) = Z.v489398 ω.w387973 a ⁅δ, δ'⁆ := by
  have h := w005232 Z.K Z.o Z.ξ w512847 a (w733522 δ) (w733522 δ')
  simpa [w473788.v080867, v963597.v489398, Derivation.commutator_apply] using h

end w387988.w430892
