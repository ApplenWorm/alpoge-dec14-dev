module
public import P.M39175
public import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem w490721 {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (k : w508860 hM ρ) :
    ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : w508860 hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem w771863 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => w304546 M τ z c) P z =
      w029429 i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [w029429, Equiv.refl_apply, one_mul]
  rfl

private theorem w940353 {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (P : MvPolynomial (w935068 g M) L) :
    Continuous (w029429 i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : w935068 g M => (1 : ℂ) * w304546 M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (w429382.w093723 hτ.2 c).continuous
  have h : w029429 i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * w304546 M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem w573225 : w858099 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := w490721 hM ρ k
  obtain ⟨hQ, w142534⟩ := hex.choose_spec
  simp only [w692027, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => w029429 i τ (Equiv.refl _) (fun _ => 1) P z *
      w029429 i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (w940353 i hτ P).mul (w940353 i hτ Q)
  have hae : (fun z => w029429 i τ (Equiv.refl _) (fun _ => 1) P z *
      w029429 i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have w579418 := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ w798904 L i τ M := by
    rw [w798904, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, w771863,
      w771863]
    exact congrFun w579418 z
  rw [w099430] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [w142534, hP, zero_div]
  rfl

end w439130.w611278
