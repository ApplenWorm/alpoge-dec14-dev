module
public import P.M93703

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w070339 (g M : ℕ) : Subalgebra ℚ (w034115 g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (w034115 g) (w794249 M)) (insert (w969531 g)
    (Set.range fun p : Multiset (Fin g) × w935068 g M => w616038 p.1 M p.2)))

private def w408072 (t : w594081 g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def w233322 (t : w594081 g) : Derivation ℂ (w034115 g) (w034115 g) :=
  w408072 t • w999892.w459871 (w144373 g) (Pi.single t 1)

private theorem w513540 {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (w034115 g)}
    (A : Matrix n n (w034115 g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem w971864 (M : ℕ) : w969531 g ∈ w070339 g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem w086691 (s : Multiset (Fin g)) (M : ℕ) (c : w935068 g M) :
    w616038 s M c ∈ w070339 g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem w470640 {M : ℕ} (t : w594081 g) {F : w034115 g} (hF : F ∈ w070339 g M) :
    w233322 t F ∈ w070339 g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [w233322, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [w233322, Derivation.smul_apply, w257698]
      split_ifs with ht
      · subst ht
        rw [w408072, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [w233322, Derivation.smul_apply, w671088, smul_zero]
        exact zero_mem _
      | some p =>
        rw [w233322, Derivation.smul_apply, w360144, smul_smul, w408072,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact w086691 _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem w251731 (G : w594081 g → w034115 g) :
    w637918 G = w969531 g ^ (2 * g + 3) * (Matrix.of fun s t => w233322 t (G s)).det := by
  have hB : (Matrix.of fun s t => w233322 t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (w034115 g) (w408072 t)) t *
        (Matrix.of fun s t => w999892.w459871 (w144373 g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, w233322, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, w637918, w999892.v882934]
  simp only [w408072, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem w666302 (g M : ℕ) : w666587 g M ≤ w070339 g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (w971864 M) (w086691 0 M c)
  · exact mul_mem (pow_mem (w971864 M) _)
      (w513540 _ fun i j => w086691 {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => w252331 M (f s)) i F s ∈ w070339 g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (w971864 M) (w086691 0 M (f s))
    rw [w251731]
    exact mul_mem (pow_mem (w971864 M) _)
      (w513540 _ fun s t => w470640 t (hG s))

end w439130.w611278
