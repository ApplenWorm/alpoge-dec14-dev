import P.M40889

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem w791084 (c : Fin 4 → F) (k l m : Fin 4) :
    c m * v132842 D c k l = c k * v132842 D c m l + c l * v132842 D c k m := by
  simp only [v132842]; ring

theorem w754044 (c : Fin 4 → F) (k l : Fin 4) : v (v132842 D c k l) = v (v132842 D c l k) := by
  have : v132842 D c k l = -v132842 D c l k := by simp only [v132842]; ring
  rw [this, Valuation.map_neg]

theorem w703784 [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * v132842 D c 2 3 = c 0 ^ 7 * v132842 D c 0 3 - c 1 ^ 7 * v132842 D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have w376869 : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ w376869
    linear_combination hD
  simp only [v132842]
  linear_combination -(D (c 3)) * e + c 3 * h'

def w965545 (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)

theorem w977880 (c : Fin 4 → F) (k l : Fin 4) : v (v132842 D c k l) ≤ w965545 D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem w121312 (c : Fin 4 → F) : ∃ k l, v (v132842 D c k l) = w965545 D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem w555394 (c : Fin 4 → F) : f670928 D v c = w965545 D v c / n746359 v c ^ 2 := rfl

end
end w439130.w208215
