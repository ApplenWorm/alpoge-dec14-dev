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

private theorem w122908 {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.w300071 (z α)) :
    ∃ Z, R.v490046 Z z :=
  (w913560.w069119 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left

private theorem w247507 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → w453644) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.v490046 Z z → R.w597018 (Q m Z z)) : R.w597018 fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.w300071 (z α)) → ∃ Z, R.v490046 Z z ∧ Q m Z z P := by
  refine .all fun m => .v142819 (Set.countable_pi fun _ => count) fun z _ => .v817128 fun hz => ?_
  obtain ⟨Z, w512847⟩ := w122908 hz
  exact (h m Z z w512847).mono fun P hP => ⟨Z, w512847, hP⟩

private theorem w693929 {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → w453644) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.w300071 (z α)) → ∃ Z, R.v490046 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → w453644} {z} (w512847 : R.v490046 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → w453644), R.v490046 Z₀ (z ∘ e.symm) ∧ R.v490046 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, w901225, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => w512847.2.1 _
  exact ⟨_, e, Z₀, w901225, by simpa [Function.comp_def] using w901225.comp e.toEmbedding, hQ⟩

variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count

private theorem w834997 : R.w597018 fun P => S.v319415.w451201 (.fin P) 𝔖 := by
  have w979313 := w247507 count (Q := fun _ Z _ P => S.v319415.v599355 (.fin P) (Set.range (S.K Z)))
    fun _ _ _ w512847 => w275980.w012005 (.w845256 w512847)
  refine (w979313.v873474 w913560.w650190).mono fun P ⟨h, hP⟩ σ _ Z z w512847 hz => ?_
  obtain ⟨m, e, Z₀, w901225, w641926, clean⟩ := w693929 h w512847 hz
  exact S.v319415.w993305 hP w641926 w512847 (S.v319415.w265937 (.w845256 w901225) e clean)

private theorem w591694 : R.w597018 fun P => ∀ (Z : Fin 2 → w453644) z, R.v490046 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.v319415.v599355 (.fin P) (Set.range (S.v319415.K ![Z 0 + Z 1, Z 0])) := by
  have w979313 : R.w597018 fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.w300071 (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.v490046 Z z ∧ S.v319415.v599355 (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .v142819 (Set.countable_pi fun _ => count) fun z _ => .v817128 fun hz => .v817128 fun w938749 => ?_
    obtain ⟨Z, w512847⟩ := w122908 hz
    exact (w275980.w012005 (w678855.w788477 w512847 w938749)).mono fun P hP => ⟨Z, w512847, hP⟩
  refine (w979313.v873474 w913560.w650190).mono fun P ⟨h, hP⟩ Z z w512847 hz w938749 => ?_
  obtain ⟨Z₀, w901225, clean⟩ := h z hz w512847.2.1 w938749
  exact S.v319415.w755599 hP w901225 w512847 w938749 clean

private theorem w855748 (hn : 0 < R.n) : R.w597018 fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    w275980.w551207 R w w' → S.v319415.v155653 (.fin P) 𝔖 w w' := by
  have w979313 := w247507 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → w275980.w551207 R (z α) (z γ) →
      S.v319415.w408019 (.fin P) (w220534 P) Z α γ)
    fun _ _ _ w512847 => .all fun _ => .all fun _ => .v817128 fun w713276 => .v817128 fun w938749 => w275980.w922498 hn w512847 w713276 w938749
  refine (w979313.v873474 w913560.w163475).mono fun P ⟨h, w247121⟩ w hw w' hw' w938749 σ _ _ Z z α γ a w713276 w512847 hα hγ w433116 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact w433116 δ h₁ h₂
  obtain ⟨m, e, Z₀, w901225, w641926, step⟩ := w693929 h w512847 hz
  have size := Exists.intro _ (w938749.w905906 w641926 w713276 w247121)
  exact S.v319415.w579494 (w913560.w280348 w247121) w641926 w512847 w713276 size (S.v319415.w534183 (.w845256 w901225) e w713276
    size (step _ _ (e.injective.ne w713276) (by simpa using w938749))) a ha

omit count in
theorem v392561 (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.w247121 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.w072617 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.v319415.w767388 𝔖 P := fun _ count =>
  ((S.w834997 count).v873474 ((S.w591694 count).v873474 (S.w855748 count hn))).w284972
end v232698

end w357961.w075803
