module
public import P.M91243
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w961043
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w765001 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w870740 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : w225675 (w381257 s u) ≤ ∑ k ∈ s, w225675 (u k) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := w933315 (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from w903466.w360789 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem w586757 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := w512847.v328050.fintype
  obtain ⟨I, hI⟩ := w512847
  let Z₁ : w131897 → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set v642603) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := w899499 ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [w063112.w507745 hI₁]
    exact w932335.w340130 _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem w339229 {h : v166225 L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → w131897 → Γ) (w512847 : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, v780494 (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (w392675 h.W Z t) (w392675 h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * w001460 τ' (Real.log N)) := by
  unfold w392675
  refine (w765001 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left (w301022 h.W (w512847 α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem w856787 {h : v166225 L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → w131897 → Γ) (w512847 : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    w225675 (w392675 h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold w392675
  refine (w870740 _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [w889675]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := w761826 (W := h.W) (w512847 α)
  calc w225675 (w851296 h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (w603083 _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (w586757    (w512847 α) (hN α))

end w883580.Field.v690086.w993584.w961043
