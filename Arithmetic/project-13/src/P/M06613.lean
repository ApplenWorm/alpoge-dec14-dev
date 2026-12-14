import P.M24180
import P.M08717

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

private theorem w291234 {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : w493996 A.tow058570 𝔽 ω) (U : A.M.Sub Unit) :
    w322504.w553964 (E.ext Unit U) = w322504.w553964 U := by
  have key := E.st.w553964 (E.ext Unit U)
  rw [E.w196184, w322504.w476142, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem w446699 : w549503 := by
  intro power act A 𝔽 _ _ ω E w395860 scalar w864385 w765535 w749871
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, w073616 (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.w167406 ℓ)
  have w258405 : ∀ U, w322504.w553964 (E.ext Unit U) = w322504.w553964 U := w291234 E
  refine ⟨{ tow058570 := E.B
            pl := fun ℓ => w877358.w317291 (T' ℓ) E.B.mass (E.w335047 ℓ (h ℓ) Unit)
              (fun S => (E.w658227 ℓ (h ℓ) S).1)
                  (fun S => (E.w658227 ℓ (h ℓ) S).2.trans (w322504.w230914 S).symm)
            w174101 := fun _ => rfl
            w282760 := fun ℓ => (h ℓ).w391798 (A.w391798 ℓ)
            w199037 := fun ℓ ι _ => E.w335047 ℓ (h ℓ) ι
            w922226 := fun _ _ => rfl
            w087250 := fun ℓ _ _ S => E.w658227 ℓ (h ℓ) S
            w789482 := fun ℓ _ _ _ _ S S' => E.w652052 ℓ (h ℓ) S S'
            w373948 := fun ℓ _ _ _ _ t S S' => E.w289452 ℓ (h ℓ) t S S'
            w167406 := a
            w378212 := fun ℓ g ι _ S => E.w918109 ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).w085186 ω t X
            w687794 := fun ℓ _ _ _ _ t X => (h ℓ).w081691 ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).w828485 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).w907824 ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).w036285 ω t t' X
            w432884 := fun ℓ _ _ _ _ t S => E.w056535 ℓ (h ℓ) t S
            w455992 := fun ℓ b S hb => E.w120497 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.v040221 π S, fun _ _ hS =>
              v747052.Sub.v146988 _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            w884336 := fun π ι _ S => w864385 π ι S
            w009409 := fun π g ι _ S => (w765535 π).1 g ι S
            w099784 := fun π ι κ _ _ S S' => (w765535 π).2.1 ι κ S S'
            w026524 := fun π ι κ _ _ t S => (w765535 π).2.2.1 ι κ t S
            w738573 := fun P s ι κ _ _ t S =>
              (w749871 P s ι κ t S).trans_eq (E.w909020 P (h P) t S).symm
            ext := E.ext Unit
            w258405 := w258405
            ext_top := w694147.w614521 (((w258405 ⊤).trans A.mass).trans E.B.mass.symm).ge
            w376335 := fun U hU => w395860.2.1 Unit U hU
            w027194 := fun π U => (w765535 π).2.2.2 U },
    ⟨{ tow419459 := ⟨E.b, E.b_eq, E.st, E.act, w395860.1, E.w196184 Unit,
          fun ℓ _ _ _ _ t S => E.w909020 ℓ (h ℓ) t S⟩
       pow := h
       w189622 := fun ℓ _ _ S => E.w439275 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end w439130.w906888
