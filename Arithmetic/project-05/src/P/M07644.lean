module
public import P.M96793
public import P.M94570
import P.M56140
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial w439130.V.w618655 w618655.w291663

section OneVariable

private lemma w969506 {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma w552968 (Q : MvPolynomial Unit ℤ) :
    Polynomial.derivative (uniqueAlgEquiv ℤ Unit Q) = uniqueAlgEquiv ℤ Unit (pderiv () Q) := by
  have hX : uniqueAlgEquiv ℤ Unit (X ()) = Polynomial.X := by simp
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p u hp =>
    cases u
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Polynomial.derivative_X, pderiv_mul,
      pderiv_X_self, map_add, map_mul, map_mul, hX, map_one]

end OneVariable

theorem w498024 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {w316707 : Type} [Fintype w316707] {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {ω : w352902 ρ}
    (hD : w605312 g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (w884877 : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      w439130.V.w618655.w991101 ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, w439130.V.w618655.v992012 (w618655.w988167 g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, w611074, w741145⟩ := hD.w426117
  obtain ⟨H, ⟨⟩, w954584, h0, h1⟩ :=
    w611074.w180678 hμ0 w741145 (g' := w618655.w988167 g) (by unfold w618655.w988167; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have w372495 : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have w974173 : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have w517172 : none ∉ T := by simp [hT]
  have w941848 : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have w551663 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v w573381 w441061 => ?_⟩, fun i => ?_, w372495,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [w974173, w551663, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [w884877, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, w287860 x v (ρ₀ i) = 0 := w441061
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (w941848 o).mp h rfl
      rwa [w372495, w332166, w090464, w963557, sub_zero] at h
    have w865778 : v none = 0 := by
      have h := key none w517172
      rw [w974173, w913840, w551663] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact w865778
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact w573381 _ ((w941848 l).mpr hl)
  · have hg2 : 2 ≤ w618655.w988167 g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [w974173]
      exact w954584.rename _
    · change w439130.V.w618655.v992012 (w618655.w988167 g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((w721313 _).v121055 (w002415 1)).mono hg2
      · exact w231464 _
  · rw [w974173, w969506, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      w552968, w969506]
    exact h1

end w387988.w607049
