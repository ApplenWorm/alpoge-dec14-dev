module

public import P.M93831
public import P.M70864
public import P.M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w513466

open w883580 w357961 w357961.w080701 w903466

variable (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem w193613 (A : v746865) {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k}
    (hX : w380137 w975236) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ w816920 A (w975236 k)) (t : List ι) :
    w381257 Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => w381257 Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using w728385 (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ w816920 A (w975236 k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (w471628 A (w975236 k)).zero
      | cons b t ih' => exact (w471628 A (w975236 k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (w734171 A hX (fun k => hu a k) hmem).2]

private theorem w898922 (A : v746865) {κ : Type} [Fintype κ] {Γ : κ → Type} {w975236 : ∀ k, w131897 → Γ k}
    (hX : w380137 w975236) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ w816920 A (w975236 k)) :
    w381257 Finset.univ (fun k => w381257 Finset.univ fun l => u l k) =
      w381257 Finset.univ fun l => w381257 Finset.univ (u l) := by
  exact w193613 A hX u hu _

theorem w051459 {sc sc' : w816080} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (q α) (a α)) (w629490 : ∀ α l, w.w514595 sc' (q α) (b α l)) (c : ℝ≥0)
    (w513829 : ∀ α (V : w131897 → ZMod (q α)), (J α).Y V = w381257 Finset.univ fun l => c • (w629490 α l).Y V)
    (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (hX : w369767 (fun ω k => X k ω)) :
    w.w300709 N J X = w381257 Finset.univ fun l => c • w.w300709 N (fun α => w629490 α l) X := by
  obtain ⟨hU, hI⟩ := w834876.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (w629490 k.1 l).Y (X k) ∈ w816920 w.A (X k) := fun l k =>
    (w471628 w.A (X k)).smul c _ ⟨(w629490 k.1 l).fix _ (hU k), (w629490 k.1 l).mean _ (hU k)⟩
  have e1 : w.w300709 N J X = w381257 Finset.univ fun k : σ × Fin N => w381257 Finset.univ fun l => c • (w629490 k.1 l).Y (X k) :=
    w660159 fun k _ => w513829 k.1 (X k)
  rw [e1, w898922 w.A hI (fun l k => c • (w629490 k.1 l).Y (X k)) hmem]
  refine w660159 fun l _ => ?_
  unfold w883580.w178017.w300709 w883580.w178017.v377735
  rw [w357961.w080701.w024786]

theorem w843679 {sc sc' : w816080} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (J' : ∀ α, w.w514595 sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1))
    (hX : w369767 (fun ω k => X k ω)) :
    dist (w.w300709 N J X) (w.w300709 N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := w834876.1 hX
  exact w780726 w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end w920300.w513466

end
