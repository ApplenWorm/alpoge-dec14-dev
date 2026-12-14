import P.M99587

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w232644
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w119088
variable {A : v166225} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem w569206 (S S' : A.M.Sub Unit) : A.B.w199037 ℓ (S ⊓ S') = A.B.w199037 ℓ S ⊓ A.B.w199037 ℓ S' := by
  have h := A.B.w373948 ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : w837720 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [v747052.Sub.w814341] using h

theorem w422231 : A.B.w199037 ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.w922226, (A.v132842 ℓ).w422231]

theorem w795289 : w386586 (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => w422231 ℓ)

theorem w023011 : Monotone (w386586 : A.M.Sub Unit → w882117 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.w199037 ℓ).mono h⟩

theorem w103253 {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : v631890.w937865 r Y) :
    v631890.w937865 r fun j => w386586 (Y j) :=
  ⟨w023011.comp_antitone hY.anti, fun j => w023011 (hY.top j), fun j hj => by rw [hY.bot j hj, w795289]⟩

theorem w084239 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (w839409 r Y Z i).1 = v631890.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : w882117 A => a.1) (fun _ _ => rfl) rfl

theorem w645236 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (w839409 r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.w199037 ℓ (Y j ⊓ Z (i - j)) := by
  simp only [w569206]
  exact Finset.apply_sup_eq_sup_comp (fun a : w882117 A => a.2 ℓ) (fun _ _ => rfl) rfl

def w170336 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.w199037 ℓ (y.step a ⊓ z.step (c - a)))

theorem w844219 (y z : A.M.F) : A.B.v345744 ℓ y z = ∫ c, (w170336 ℓ y z c).toReal := rfl

theorem w516417 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) (c : ℝ) : w170336 ℓ y z c =
    (w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [w170336, w882117.index, w084239, ← hy.w074669 hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.v132842 ℓ).T.w895721 _ (Finset.sup_le fun a _ => ?_))
  · simp only [w645236, Finset.sup_image, Function.comp_def, hz.w789773 hδ, le_refl]
  · refine ((A.B.w199037 ℓ).mono (hy.w316778 hδ c a)).trans ?_
    rw [hz.w789773 hδ, w569206]
    exact (v631890.w235135 (w103253 (hy.w616492 hδ le_rfl).1) (w103253 (hz.w616492 hδ le_rfl).1).anti _ _).2 ℓ

end w119088

open w119088 in
theorem w771727 : w119088 := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.w616492 hδ le_rfl
  obtain ⟨w512847, hz'⟩ := hz.w616492 hδ le_rfl
  simp only [w844219, w516417 ℓ hδ hy hz]
  refine w449887 hδ (fun i => ((w839409 _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.v132842 ℓ).T.w644840 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((v631890.w235135 (w103253 hY) (w103253 w512847).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.w199037 ℓ).mono (le_top.trans hy'.ge))
      ((A.B.w199037 ℓ).mono (le_top.trans (hz'.ge.trans (w512847.anti (by omega)))))
  · rw [w084239, v631890.w641582 w512847 (not_le.1 h), w422231]
    exact bot_le

end w439130.w906888.v602443.w232644
