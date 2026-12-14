import P.M11493
import P.M90557

set_option autoImplicit false
noncomputable section
namespace w419881.w383129
open MvPolynomial w957154.A w419881.w688233 w419881.w351627
section
variable (K : w032377) {Γ Δ Θ : w632472} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem v888293 (s : v838904 Γ Δ σ) {τ : Θ.α → Δ.α} (t : v838904 Δ Θ τ) : v838904 Γ Θ fun b => σ (τ b) := w871141 K s t
theorem w584435 (s : v838904 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : w063846 Δ v) : v838904 (Γ.w899098 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem w354098 (t : w568236 Γ ι) (h : w417231 Γ n) : w568236 Γ fun a => Fin (n a) → Option (ι a) := ((K.w698839 Γ _ ι n).2.2.1 ((K.w698839 Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : w295602 Γ x) : w295602 (Γ.w899098 κ) fun z i => x z.1 (z.2, i) := by
  have s := v653153 K (Γ.w899098 κ) fun z => ι z.1
  exact (w191004 K (v888293 K (v653153 K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (w237790 K (w184345 K s (v933449 K Γ κ)) (v933449 K (Γ.w899098 κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : w568236 Γ ι) (t' : w568236 Γ κ)
include t t'
theorem w095070 {P : ∀ a, κ a → v921748 (ι a)} (p : w309431 (Γ.w899098 κ) fun z => P z.1 z.2) : v568754 Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := w454046 K Γ ι
  have s' := v653153 K (Γ.w427383 ι) fun z => κ z.1
  have q := w462872 K (w584435 K (v888293 K s s') (v933449 K (Γ.w427383 ι) fun z => κ z.1)) p
  have x := w119351 K s' (v098781 K Γ ι)
  have y := w864074 K (v888293 K s s') t
  have z := eq K (w130823 K y q x) (v356603 K _)
  exact (w379053 K (w864074 K s t') z :)
theorem w578716 (hn : w417231 Γ n) (Φ : ∀ a, (κ a → v921748 (ι a)) → Prop)
    (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ P : ∀ b, κ (σ b) → v921748 (ι (σ b)), (w309431 (Δ.w899098 fun b => κ (σ b)) fun z => P z.1 z.2) → w418122 Δ fun b => Φ (σ b) (P b)) :
    w418122 Γ fun a => ∃ P : κ a → v921748 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.w455305 Γ ι t).1 n hn).1
  have s := w454046 K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := v888293 K s (v653153 K (Γ.w427383 fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.w427383 fun a => κ a × (Fin (n a) → Option (ι a))) (v098781 K Γ _)
  have q := ((K.w455305 _ _ (w864074 K s' t)).1 _ (w184345 K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => v752736 fun u => z.2 (k, u)) q
  refine v694194 (w604243 K (w917920 K t' (w354098 K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem v498200 : v801397.w362864 := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (v653153 K Γ fun _ => ℕ) _ (v933449 K Γ fun _ => ℕ)), fun κ _ _ Φ t' => w578716 K t t' hn Φ, fun U Φ u h => ?_⟩
  exact v694194 (w578716 K t (w616670 K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (w464246 K (pS K s u) (w095070 K (w864074 K s t) (w864074 K s (w616670 K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end w419881.w383129
