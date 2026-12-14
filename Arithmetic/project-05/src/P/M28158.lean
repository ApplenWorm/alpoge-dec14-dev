module
public import P.M62425

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

namespace w563970

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

theorem w303945 (p : MvPolynomial (Fin 2) F) (hp : ∀ m, p.coeff m ∈ E) :
    ∃ q : MvPolynomial (Fin 2) E, q.map (algebraMap E F) = p := by
  have : p ∈ Set.range (MvPolynomial.map (algebraMap E F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 ha
    exact ⟨⟨_, hp m⟩, rfl⟩
  exact this

theorem w207732 {q : MvPolynomial (Fin 2) E} {n : ℕ}
    (hq : (q.map (algebraMap E F)).IsHomogeneous n) : q.IsHomogeneous n := by
  intro d hd
  apply hq
  rw [coeff_map]
  exact (map_ne_zero_iff _ (algebraMap E F).injective).2 hd

end w563970

open w563970 in
theorem w619432 : w563970 := by
  intro F _ _ E δ f c hc hE
  choose g hg using fun e => w303945 E (C c * f.form e) (fun m => by
    rw [coeff_C_mul]; exact hE e m)
  refine ⟨⟨g, fun e => w207732 E ?_, ?_⟩, hg⟩
  · rw [hg e]
    intro d hd
    rw [coeff_C_mul] at hd
    exact f.homogeneous e (right_ne_zero_of_mul hd)
  · intro x hx
    let φ : AlgebraicClosure E →ₐ[E] AlgebraicClosure F := IsAlgClosed.lift
    have w579418 : ∀ e, aeval (φ ∘ x) (f.form e) = 0 := by
      intro e
      have h1 : aeval (φ ∘ x) (g e) = 0 := by
        change aeval (fun i => φ (x i)) (g e) = 0
        rw [← MvPolynomial.comp_aeval_apply, hx e, map_zero]
      rw [← aeval_map_algebraMap F, hg e, map_mul, aeval_C] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        ((map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 hc)
    have h2 := f.coprime (φ ∘ x) w579418
    funext i
    exact φ.toRingHom.injective (by simpa using congrFun h2 i)

end w439130.w165611
