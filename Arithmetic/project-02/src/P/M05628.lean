import P.M99255

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w232644
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

variable {A : v166225}

private theorem w795289 : w386586 (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.w922226 ℓ ⊥).trans (A.v132842 ℓ).w422231)

private theorem w023011 : Monotone (w386586 : A.M.Sub Unit → w882117 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.w199037 ℓ).mono h⟩

private theorem w630721 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (w386586 S).index ℓ = 0 :=
  (A.v132842 ℓ).T.w644840 le_rfl

private theorem w103253 {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : v631890.w937865 r Y) :
    v631890.w937865 r fun j => w386586 (Y j) :=
  ⟨w023011.comp_antitone hY.anti, fun j => w023011 (hY.top j), fun j hj => by rw [hY.bot j hj, w795289]⟩

private theorem w084239 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (w839409 r Y Z i).1 = v631890.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : w882117 A => a.1) (fun _ _ => rfl) rfl

theorem w845906 (good : w133264) : w475358 := by
  intro A r Y Z hY w512847 q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨w660186, hcmp⟩ := good A
  have key := v631890.w595259 (w103253 hY) (w103253 w512847) hq (congrArg w386586 h0) w882117.w767388
    (fun j => ⟨w660186 _ (h j).1, w660186 _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (w882117.index a ℓ).toReal)
    (by rw [← w795289]; simp only [w630721]; simpa [w386586] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [w630721, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← w084239]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [w839409, w386586] at this ⊢; linarith)

end w439130.w906888.v602443.w232644
