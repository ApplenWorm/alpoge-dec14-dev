module
public import P.M51629
public import P.M37220
public import P.M93973
public import P.M08120
public import P.M94543

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime]

theorem w575147 {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    v040221 p j ∘ w339665 E₁ E₂ v = w339665 (v040221 p j ∘ E₁) (v040221 p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, w339665]
    rw [w315292 hj, w574632 hj]
    congr 2
    unfold v040221
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem w057850 {n j : ℕ} (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    v040221 p j ∘ w734374 E₁ E₂ v = w734374 (p := p) (v040221 p j ∘ E₁) (v040221 p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem w382690 {η l : ℝ} (w054873 : w247121 η l ⊆ v383305 p) :
    Measurable ((lo η l).toNNReal • w609296 η l) ∧ (∀ μ, ((lo η l).toNNReal • w609296 η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ v383305 p, ((lo η l).toNNReal • w609296 η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, w609296]
    by_cases h : μ ∈ w247121 η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ w247121 η l := fun h => hμ (w054873 h)
    simp [w609296, Set.indicator_of_notMem this]

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w024162 {η l : ℝ} (h : w080701.w478944 p η l) (w054873 : w247121 η l ⊆ v383305 p) (L : w057328 D η l) {m : ℕ}
    (hm : m < n) (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    w372404 S n (w398937 (m + 1) ((lo η l).toNNReal • w609296 η l)) (w398937 m ((lo η l).toNNReal • w609296 η l)) E₁ E₂ v =
      (lo η l).toNNReal • w501155 (L.G (m + 1)) ((L.G m).up (m + 1)) (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, w700477, w307406⟩ := w382690 w054873
  have hU := (w418397 (p := p) hE v).1
  have h1 : w369767 (w339665 E₁ E₂ v) := w369767.v206528 hU
  have h2 : w369767 (w734374 E₁ E₂ v) := w369767.snd hU
  unfold w372404 w501155
  rw [w147298 S hmeas ⟨_, w700477⟩ hm h1, w147298 S hmeas ⟨_, w700477⟩ hm.le h2, w530749 w307406,
    S.w501587 (w516697 w054873) _ hm h1, S.w501587 (w516697 w054873) _ hm.le h2, w658576]
  congr 2
  · show S.Z (w609296 η l) (m + 1) (v040221 p (m + 1) ∘ w339665 E₁ E₂ v) = _
    rw [w575147 hm, S.link η l h w054873 L (m + 1) _ (by rw [← w575147 hm]; exact w551233.w185481 hm h1)]
  · show S.Z (w609296 η l) m (v040221 p m ∘ w734374 E₁ E₂ v) = L.G m (v040221 p m ∘ w734374 (v040221 p (m + 1) ∘ E₁) (v040221 p (m + 1) ∘ E₂) v)
    rw [S.link η l h w054873 L m _ (w551233.w185481 hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (w619936 (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (w619936 (Nat.le_succ m) hm _).symm

end w883580.Cone
