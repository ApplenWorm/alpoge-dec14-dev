module
public import P.M63480
public import P.M05607
public import P.M52545
public import P.M47067

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w015655
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

theorem w086172 {K : Type} [Field K] (W : w058570 K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : w131897 → A) :
    w851296 W (fun o => φ (f (Y o))) = w851296 W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply w715882
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

variable (D : w656129 w c c₁ k κ w255117 w875734) {X : κ × Fin D.N → w131897 → w778835 w.D w875734}

open Classical in
theorem w854401 (hX : w369767 fun o i => X i o) {p : v921748 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    w381257 Finset.univ (fun i : κ × Fin D.N => (D.w392112 i.1 p).toNNReal • w851296 w.W (fun o =>
      (Ideal.Quotient.mk (D.w663594 p) (w.w623945 D.σ (X i) o), w847494 (D.Ω i.1) (X i o), ()))) = D.w637167 X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.w949725.w768198.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have w004919 : ∀ α, w255117 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.w387922 α]; simp only [w656129.M, w656129.N₀, mul_assoc]
  have w805384 : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← w004919 α]; exact NeZero.ne _
  have w243120 : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := w805384 i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne w875734 (by rw [D.w228705 i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.v072991 D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.v072991 1 j) := fun j => by
    simp only [Ext.v072991, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have w217862 := D.w890233 p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (w637941 p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.w949725.w243462, w217862.2.1]
    have e1 : ∀ i : κ × Fin D.N, w851296 w.W (fun o =>
        (Ideal.Quotient.mk (D.w663594 p) (w.w623945 D.σ (X i) o), w847494 (D.Ω i.1) (X i o), ())) =
          w851296 w.W (D.w586213 X p i) := by
      intro i
      haveI := (w243120 i).1; haveI := (w243120 i).2.1; haveI := (w243120 i).2.2
      exact w086172 w.W (w104120 (w.v072991 D.σ) (D.w663594 p) w.m0 (D.M i.1) (q := w875734))
        (fun x : w778835 w.D w875734 => (p.1.ι (w136914 (w.v072991 1) (w645413 w.m0 (D.M i.1) x)),
          w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (w915625 (w255117 := w255117 i.1) (w004919 i.1) (D.w228705 i.1) (w.v072991 1) (w.v072991 D.σ) _ hσ' p.1.ι hι
          (fun a => w217862.1 a) (by simp only [w656129.w663594, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold w656129.w637167
    rw [if_pos hPs]
    simp only [w392675]
    congr 1
    funext i
    rw [e1 i]
    simp only [w656129.w392112, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, w851296 w.W (fun o =>
        (Ideal.Quotient.mk (D.w663594 p) (w.w623945 D.σ (X i) o), w847494 (D.Ω i.1) (X i o), ())) =
          w851296 w.W (D.w488433 X i) := by
      intro i
      haveI := (w243120 i).1; haveI := (w243120 i).2.1; haveI := (w243120 i).2.2
      exact w086172 w.W (w104120 (w.v072991 D.σ) (D.w663594 p) w.m0 (D.M i.1) (q := w875734))
        (fun x : w778835 w.D w875734 => (w909024 (w.v072991 1) D.N₀ (w136914 (w.v072991 1) (w645413 w.m0 (D.M i.1) x)),
          w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (w913898 (w255117 := w255117 i.1) (w004919 i.1) (D.w228705 i.1) (w.v072991 1) (w.v072991 D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [w656129.w663594, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := w834876.mp hX
    have w418712 : w380137 (D.w488433 X) := w908958 hU.2 (fun i (x : w778835 w.D w875734) =>
      (w909024 (w.v072991 1) D.N₀ (w136914 (w.v072991 1) (w645413 w.m0 (D.M i.1) x)), w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have w820612 : ∀ i, Loc (D.w488433 X i) := w418712.1
    unfold w656129.w637167
    rw [if_neg hPs, w656129.w335949, ← w231015 w.W w418712 w820612, ← w568908]
    simp only [w392675]
    congr 1
    funext i
    rw [e2 i]
    simp only [w656129.w392112, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end w883580.Field.v690086.w015655
