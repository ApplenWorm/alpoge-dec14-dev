module
public import P.M73951
public import P.M93004
public import P.M96476

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open MvPolynomial Module w439130.V.w618655

variable (S : w192698) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem w029229 (w560522 : Fin N × Fin (S.r + 1)) : y w560522 ∈ gen (v220501 θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr w560522), rfl⟩

theorem w761785 (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (v220501 θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem w509576 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (v220501 θ lam y) := by
  have w812566 : algebraMap S.k C θ ∈ gen (v220501 θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have w428092 : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (v220501 θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 w812566)
  exact w428092 ⟨t, ht, rfl⟩

def v779970 (j : Fin N) (l : Fin (S.r + 1)) : gen (v220501 θ lam y) := ⟨y (j, l), w029229 S θ lam y (j, l)⟩

def w330104 (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem w861197 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : w330104 S lam y n o j i l ∈ gen (v220501 θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (w761785 S θ lam y _) ?_)
  exact w630122.w713358 (gen (v220501 θ lam y)).toSubalgebra (w509576 S θ lam y hθ)
    (fun m => w029229 S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (v220501 θ lam y) :=
  ⟨w330104 S lam y n o j i l, w861197 S θ lam y hθ n o j i l⟩

def v015178 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (J : Fin d → Fin p) : gen (v220501 θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * w107538 t (v779970 S θ lam y j₀ l)).det

end w387988.w430892.w870462
