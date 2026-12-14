module
public import P.M45519

@[expose] public section

noncomputable section
namespace w387988.w430892.w146430
open MvPolynomial w439130.V.w618655

variable (S : w192698)

private theorem w579896 {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : w206673 e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem w459190 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.w470033 g P o ξ T) {x : S.G.v294081 S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.v753664 w) (hgen : w206673 e ξ T w) : x ∈ S.w213036 P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := w579896 S hξ hgen
  exact (w473788.v294081.w486827 hP.2.1 hx hξ hw).2 hgen.1

theorem w677053 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.w470033 g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.w213036 P ↔ S.v089970 τ x ∈ S.w213036 P)
    {x : S.G.v294081 S.E} {w : Fin (S.r + 1) → S.E} (hx : x.v753664 w) (hgen : w206673 e ξ T w) :
    (S.v089970 τ x).v753664 (fun l => τ (w l)) ∧ w206673 e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := w579896 S hξ hgen
  have w040810 : (S.v089970 τ x).v753664 (fun l => τ (w l)) :=
    S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨w040810, ?_, ?_⟩
  · have hmem := (hloc x).1 (w459190 S hP hx hgen)
    exact (w473788.v294081.w486827 hP.2.1 w040810 hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, w152520, w954584, hH⟩
    refine hgen.2 ⟨H, w152520, w954584, ?_⟩
    have w428092 : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [w428092, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end w387988.w430892.w146430
