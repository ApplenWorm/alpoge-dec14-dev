module
public import P.M59858
public import P.M63356
public import P.M64188
import P.M01460

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)

private theorem w413852 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) (m : ℕ)
    {Q : (Fin m → w453644) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ Z z, R.v490046 Z z → R.w597018 (Q Z z)) : R.w597018 fun P => ∀ z : Fin m → ℕ → ℝ,
      (∀ α, z α ∈ 𝔖) → (∀ α, R.w300071 (z α)) → ∃ Z, R.v490046 Z z ∧ Q Z z P := by
  have : Countable 𝔖 := count.to_subtype
  have key : ∀ y : Fin m → 𝔖, R.w597018 fun P => (∀ α, R.w300071 (y α : ℕ → ℝ)) →
      ∃ Z, R.v490046 Z (fun α => (y α : ℕ → ℝ)) ∧ Q Z (fun α => (y α : ℕ → ℝ)) P := fun y =>
    w913560.w597018.v817128 fun hy => by
      obtain ⟨Z, w512847, -⟩ := w913560.w069119 (R := R) (σ := Empty) (Z := fun e => e.elim) (fun e => e.elim) hy
      exact (h Z _ w512847).mono fun P hP => ⟨Z, w512847, hP⟩
  exact (w913560.w597018.all key).mono fun P hP z hz hs => hP (fun α => ⟨z α, hz α⟩) hs

private theorem w834997 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.w597018 fun P => S.v319415.w451201 (.fin P) 𝔖 := by
  have hm : ∀ m : ℕ, R.w597018 fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.w300071 (z α)) →
      ∃ Z, R.v490046 Z z ∧ S.v319415.v599355 (.fin P) (Set.range (S.v319415.K Z)) :=
    fun m => w413852 count m fun Z _ w512847 =>
      w275980.w012005 (S := S) (w678855.w889322.w845256 w512847)
  refine ((w913560.w597018.all hm).v873474 w913560.w650190).mono fun P hP => ?_
  intro σ _ Z z w512847 hz
  obtain ⟨hP, w112801⟩ := hP
  let e := Fintype.equivFin σ
  have w886162 : R.v490046 (Z ∘ e.symm) (z ∘ e.symm) := w512847.comp e.symm.toEmbedding
  obtain ⟨Z₀, w901225, hc⟩ := hP _ (z ∘ e.symm) (fun α => hz _) w886162.2.1
  have h := S.v319415.w265937 (w678855.w889322.w845256 w886162) e (S.v319415.w993305 w112801 w901225 w886162 hc)
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rwa [e'] at h

private theorem w591694 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.w597018 fun P => ∀ (Z : Fin 2 → w453644) z, R.v490046 Z z → (∀ α, z α ∈ 𝔖) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.v319415.v599355 (.fin P) (Set.range (S.v319415.K ![Z 0 + Z 1, Z 0])) := by
  have h2 := w413852 count 2 (Q := fun Z z P =>
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      S.v319415.v599355 (.fin P) (Set.range (S.v319415.K ![Z 0 + Z 1, Z 0])))
    fun Z z w512847 => w913560.w597018.v817128 fun hz => w275980.w012005 (S := S) (w678855.w788477 w512847 hz)
  refine (h2.v873474 w913560.w650190).mono fun P hP Z z w512847 hz w513829 => ?_
  obtain ⟨Z₀, w901225, hc⟩ := hP.1 z hz w512847.2.1
  exact S.v319415.w755599 hP.2 w901225 w512847 w513829 (hc w513829)

private theorem w855748 (hn : 0 < R.n) {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable) :
    R.w597018 fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖, w275980.w551207 R w w' → S.v319415.v155653 (.fin P) 𝔖 w w' := by
  have hm : ∀ m : ℕ, R.w597018 fun P => ∀ z : Fin m → ℕ → ℝ, (∀ α, z α ∈ 𝔖) → (∀ α, R.w300071 (z α)) →
      ∃ Z, R.v490046 Z z ∧ ∀ α γ : Fin m, α ≠ γ → w275980.w551207 R (z α) (z γ) →
        S.v319415.w408019 (.fin P) (w220534 P) Z α γ :=
    fun m => w413852 count m fun Z z w512847 =>
      w913560.w597018.all fun α => w913560.w597018.all fun γ =>
      w913560.w597018.v817128 fun w713276 => w913560.w597018.v817128 fun w938749 => w275980.w922498 hn w512847 w713276 w938749
  refine (((w913560.w597018.all hm).v873474 w913560.w650190).v873474 w913560.w163475).mono fun P hP => ?_
  obtain ⟨⟨hP, w112801⟩, w054873⟩ := hP
  intro w hw w' hw' w938749 σ _ _ Z z α γ a w713276 w512847 hα hγ hz hI
  have hz' : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h1 : δ = α
    · rwa [h1, hα]
    by_cases h2 : δ = γ
    · rwa [h2, hγ]
    exact hz δ h1 h2
  have w266013 : w275980.w551207 R (z α) (z γ) := by rw [hα, hγ]; exact w938749
  let e := Fintype.equivFin σ
  have w886162 : R.v490046 (Z ∘ e.symm) (z ∘ e.symm) := w512847.comp e.symm.toEmbedding
  obtain ⟨Z₀, w901225, hs⟩ := hP _ (z ∘ e.symm) (fun β => hz' _) w886162.2.1
  have w633336 : w275980.w551207 R ((z ∘ e.symm) (e α)) ((z ∘ e.symm) (e γ)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact w266013
  have w627124 : e α ≠ e γ := e.injective.ne w713276
  have h1 := S.v319415.w579494 w112801 w901225 w886162 w627124 ⟨_, w633336.w905906 w901225 w627124 w054873⟩ (hs _ _ w627124 w633336)
  have h2 := S.v319415.w534183 (w678855.w889322.w845256 w886162) e w713276 ⟨z α, by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; exact w266013.w905906 w512847 w713276 w054873⟩ h1
  have e' : (Z ∘ e.symm) ∘ e = Z := by funext β; simp
  rw [e'] at h2
  exact h2 a hI

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

omit count in
theorem v392561 (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.v319415.w767388 𝔖 P := by
  intro 𝔖 count
  obtain ⟨𝒢, h𝒢, w892596, w926297⟩ := ((w834997 S count).v873474
    ((w591694 S count).v873474 (w855748 S hn count))).w284972
  exact ⟨𝒢, h𝒢, w892596, w926297⟩
end v232698

end w357961.w075803
