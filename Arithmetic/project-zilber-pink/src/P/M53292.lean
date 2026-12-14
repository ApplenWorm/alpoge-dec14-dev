module
public import P.M63944
public import P.M52908

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w696642
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w876347 {w : w178017 L} {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ]
    {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.w613840 w688360 σ κ w032288 β c) {N₁ N₂ : κ → ℕ} (h₁ : U.w668408 N₁)
    (h₂ : U.w668408 N₂) {X₁ : ∀ α, w131897 → w778835 w.D (N₁ α)} {X₂ : ∀ α, w131897 → w778835 w.D (N₂ α)} (hN : N₁ = N₂)
    (hX : HEq X₁ X₂) : U.w978769 N₁ h₁ X₁ = U.w978769 N₂ h₂ X₂ := by
  subst hN
  cases hX
  rfl

theorem w767379 (w : w178017 L) {n n' : ℕ} (e : n = n') (X : w131897 → w778835 w.D n)
    (h : (w131897 → w778835 w.D n) = (w131897 → w778835 w.D n')) : w.w623945 1 (cast h X) = w.w623945 1 X := by
  subst e
  rfl

theorem w877042 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∈ S) :
    w917645 S N N' α = N' α := by
  simp [w917645, h]

theorem w368071 {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ} {α : κ} (h : α ∉ S) :
    w917645 S N N' α = N α := by
  simp [w917645, h]

theorem w422143 (w : w178017 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) {α : κ} (h : α ∈ S) :
    HEq (w640443 w S Y Y' α) (Y' α) := by
  unfold w640443
  split
  · exact cast_heq _ _
  · contradiction

theorem w833739 (w : w178017 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) {α : κ} (h : α ∉ S) :
    HEq (w640443 w S Y Y' α) (Y α) := by
  unfold w640443
  split
  · contradiction
  · exact cast_heq _ _

theorem w660393 (w : w178017 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) {α : κ} (h : α ∈ S) :
    w.w623945 1 (w640443 w S Y Y' α) = w.w623945 1 (Y' α) := by
  unfold w640443
  split
  · exact w767379 w (w877042 h).symm _ _
  · contradiction

theorem w905608 (w : w178017 L) {κ : Type} [DecidableEq κ] {S : Finset κ} {N N' : κ → ℕ}
    (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) {α : κ} (h : α ∉ S) :
    w.w623945 1 (w640443 w S Y Y' α) = w.w623945 1 (Y α) := by
  unfold w640443
  split
  · contradiction
  · exact w767379 w (w368071 h).symm _ _

theorem w385132 (hH : w416668 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : ∀ α, K.w677233 (N α)) (hN' : ∀ α, K.w677233 (N' α))
      (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) (w534867 : κ → ℕ) [∀ α, NeZero (w534867 α)]
      (Z : ∀ α, w131897 → w778835 w.D (w534867 α)), (∀ α, K.w677233 (w534867 α)) → (∀ α, w534867 α * K.Γ ≤ 2 * N α) →
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S → w369767 (fun o => ((fun α => w640443 w S Y Y' α o), Z α₀ o))) →
      (∀ S : Finset κ, w369767 (fun o α => w640443 w S Y Y' α o)) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      (∀ α, v780494 (fun o => w.w623945 1 (Y' α) o ≠ w.w623945 1 (Y α) o + m * w.w623945 1 (Z α) o) ≤ sc.τ / 4) →
      dist (w.w420401 p (K.U.w978769 N' (K.w858108 hN') Y')) (w.w420401 p (K.U.w978769 N (K.w858108 hN) Y)) ≤
        Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
  obtain ⟨c₂, hc₂⟩ := w950838 hH
  refine ⟨c₂, fun c hc cF w sc g w465045 σ p κ _ _ K N N' _ _ hN hN' Y Y' w534867 _ Z w796781 w799734 w721042 w315701 m hm w371883 hY => ?_⟩
  have hS : ∀ (S : Finset κ) (α : κ), K.w677233 (w917645 S N N' α) := fun S α => by
    unfold w917645
    split_ifs
    exacts [hN' α, hN α]
  have key : ∀ S : Finset κ,
      dist (w.w420401 p (K.U.w978769 (w917645 S N N') (K.w858108 (hS S)) (w640443 w S Y Y')))
        (w.w420401 p (K.U.w978769 N (K.w858108 hN) Y)) ≤ S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · rw [w876347 K.U (K.w858108 (hS ∅)) (K.w858108 hN)
        (funext fun α => w368071 (Finset.notMem_empty α))
        (Function.hfunext rfl fun α α' h => by
          cases h
          exact w833739 w Y Y' (Finset.notMem_empty α))]
      simp
    · intro a S ha ih
      have w424931 := hc₂ c hc cF w sc g w465045 σ p κ K a (w917645 S N N') (w917645 (insert a S) N N')
        (K.w858108 (hS S)) (K.w858108 (hS _)) (hS S) (hS _)
        (fun α hα => by simp [w917645, hα]) (w640443 w S Y Y') (w640443 w (insert a S) Y Y')
        (fun α hα => by
          by_cases w041679 : α ∈ S
          · exact (w422143 w Y Y' (Finset.mem_insert_of_mem w041679)).trans
              (w422143 w Y Y' w041679).symm
          · exact (w833739 w Y Y' (by simp [hα, w041679])).trans
              (w833739 w Y Y' w041679).symm)
        (w534867 a) (Z a) (w796781 a) (by rw [w368071 ha]; exact w799734 a) (w721042 S a ha) (w315701 _) m hm w371883
        (by
          rw [w660393 w Y Y' (Finset.mem_insert_self a S), w905608 w Y Y' ha]
          exact hY a)
      calc _ ≤ _ := dist_triangle _ (w.w420401 p (K.U.w978769 (w917645 S N N') (K.w858108 (hS S))
              (w640443 w S Y Y'))) _
        _ ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) + S.card * (2 * (4 * sc.T ^ (-9 : ℤ))) := add_le_add w424931 ih
        _ = (insert a S).card * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring
  have h := key Finset.univ
  rw [w876347 K.U (K.w858108 (hS _)) (K.w858108 hN')
    (funext fun α => w877042 (Finset.mem_univ α))
    (Function.hfunext rfl fun α α' h => by
      cases h
      exact w422143 w Y Y' (Finset.mem_univ α))] at h
  simpa [Finset.card_univ] using h

end w883580.Field.v690086.w993584.w696642
