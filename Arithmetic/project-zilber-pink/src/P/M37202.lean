module
public import P.M87540
import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w150658
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem w447003 {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    w604244 n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold w604244
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem w830656 (g : w566519) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    w604244 n (w564402 g iA Q) = w604244 1 (w564402 g iA Q) := by
  have ha : ∀ m, m ≠ 0 → w564402 g iA Q m = 0 := fun m hm => by
    funext μ
    simp [w564402, w566519.w771401, hm]
  rw [w447003 ha hn, w447003 ha le_rfl]

private theorem w932424 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, w578199⟩ := h.w731748
  have h' := (w188743 (w578199 j) (w578199 k) (hd hjk)).w205776 g⁻¹
  have e : ∀ {Θ : Type} (Y : w131897 → Θ), w205776 g⁻¹ (w205776 g Y) = Y := fun Y => by
    simpa using w063112.w099624 g⁻¹ Y
  rwa [e, e] at h'

theorem w982733 {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc g w465045 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.w668408 N) (w046264 : ∀ α, w131897 → w778835 w.D (N α)) (hL : w369767 (fun o α => w046264 α o)) (α : κ) :
    w604244 1 (w564402 g (K.iA α) (w998438 p)) - (sc.T ^ 5)⁻¹ ≤ w530770 (K.U.w978769 N hN w046264) (w851296 w.W (w046264 α)) := by
  classical
  haveI : w.W.IsDense := Ext.w175832 _
  obtain ⟨Λ, w167635, -⟩ := K.good κ N id Function.injective_id hN
  have w575759 : K.U.w978769 N hN w046264 = Λ.v749107 w046264 := (w167635 w046264 hL).symm
  have hU := w834876.1 hL
  have hsum : ∑ γ, w530770 (w851296 w.W (w046264 α)) (Λ.part γ (w046264 γ)) ≤ w530770 (K.U.w978769 N hN w046264) (w851296 w.W (w046264 α)) := by
    rw [w575759, w044525]
    exact w357961.w080701.w667358 _ _ _
  have w579418 : ∀ γ, γ ≠ α → w530770 (w851296 w.W (w046264 α)) (Λ.part γ (w046264 γ)) = 0 := by
    intro γ hγ
    rw [w044525]
    exact (w075432 (w932424 hU.2 hγ) (Λ.fix γ (w046264 γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => w579418 γ h) (by simp)] at hsum
  have hα := Λ.w666091 α (w046264 α) (hU.1 α)
  have he : Function.extend id (fun β => w564402 g (K.iA β) (w998438 p)) 0 α = w564402 g (K.iA α) (w998438 p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : w178017.w085601 sc (w178017.w140335 id σ fun β => w564402 g (K.iA β) (w998438 p)) α =
      w604244 1 (w564402 g (K.iA α) (w998438 p)) := by
    unfold w178017.w085601
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [w178017.w140335, hτ, w604244]) (by simp)]
    simp only [w178017.w140335, if_pos rfl]
    rw [he]
    exact w830656 g (K.iA α) (w998438 p) sc.w098468
  rw [hm, w044525] at hα
  linarith [(abs_le.1 hα).1]

end w883580.Field.v690086.w993584.w150658
