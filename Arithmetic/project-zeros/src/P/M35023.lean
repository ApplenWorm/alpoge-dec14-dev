module
public import P.M42866
public import P.M56326
public import P.M02706

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w975569
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w775305 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → w131897 → w778835 E.w.D E.top, E.w295295 W →
    (∀ i, v780494 (fun ω => E.v163401 (2 * F.r) (W i) ω ≠ E.w943211 (w818103 (Fin F.M)) (2 * F.r) F.w110366 i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : w354910 L) (w : Fin F.M → ℝ≥0), w354910.w662836 E.g F.m a₀ → w354910.w662836 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      w530770 (E.S.v040221 (E.ℛ.w293067 a₀ F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k)))
        (E.S.v040221 (E.w158919 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w862889 hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := w641658 (L := L)
  obtain ⟨c₃, h₃⟩ := w269304 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ w007298 hle₁ hw => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨w604799, w910240, -, -⟩ := h₂ E w463963 F
  obtain ⟨w344235, w438970, w082701, hts', w446516, hfm, hgm⟩ := h₃ E w530396 F
  have w817022 : E.w323743 F.m F.y F.q := w604799 F.y (by simp) F.q (by simp)
  have w118102 : E.w323743 F.m F.y F.q₁ := w604799 F.y (by simp) F.q₁ (by simp)
  have w174877 : E.w323743 F.m F.c E.top := w604799 F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → w354910 L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → w354910 L := fun i => i.elim 0 fun j => w j • F.c
  have w741467 : ∀ i, E.w323743 F.m (a i) (F.w397086 i) := by
    intro i
    cases i with
    | none =>
      unfold w541013.w323743
      exact ⟨w817022.1, w817022.2.1, w817022.2.2.1, ha₀, w817022.2.2.2.2⟩
    | some _ =>
      unfold w541013.w323743
      exact ⟨w118102.1, w118102.2.1, w118102.2.2.1, ha₁, w118102.2.2.2.2⟩
  have hfc : ∀ i, E.w323743 F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : w354910.w662836 E.g F.m (0 : w354910 L) := h0 ▸ w122085 w174877.2.2.2.1 zero_le_one
      unfold w541013.w323743
      exact ⟨w174877.1, w174877.2.1, w174877.2.2.1, hon, w174877.2.2.2.2⟩
    | some j =>
      unfold w541013.w323743
      exact ⟨w174877.1, w174877.2.1, w174877.2.2.1, w122085 w174877.2.2.2.1 (hw j), w174877.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.v500975 F.w826070 τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact w007298 τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.v500975 F.w819744 τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (w344235 τ j' μ')
  have w731027 : ∀ i, E.v886155 F.m (2 * F.r) (F.w397086 i) := by
    intro i
    cases i with
    | none => exact w910240 F.q (by simp)
    | some _ => exact w910240 F.q₁ (by simp)
  have w366770 : ∀ _ : Option (Fin F.M), E.v886155 F.m (2 * F.r) E.top := fun _ => w910240 E.top (by simp)
  have w513829 : E.w295295 F.w110366 := (w180326 F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have w512847 := E.w472339
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
    have w180398 : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left w512847 w180398
    push_cast
    linarith
  have hX' := w834876.1 w513829
  have hxo : ∀ i, w521195 (E.ℛ.w293067 (a i) (F.w397086 i) (F.w110366 i)) ∧ v050344 (F.w110366 i) (E.ℛ.w293067 (a i) (F.w397086 i) (F.w110366 i)) := by
    intro i
    have hT : w733139 E.w E.sc E.w229224 E.B F.m (a i) :=
      ⟨(w741467 i).1, (w741467 i).2.1, E.g, E.w654594, E.w989337, (w741467 i).2.2.2.1⟩
    exact ⟨E.ℛ.w252960 (F.w110366 i) hT (w741467 i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.w110366 i) hT (w741467 i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.w158919 a F.w397086 F.w110366 =
      E.ℛ.w293067 a₀ F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 a₁ F.q₁ (F.w220291 k) :=
    w928864.w352778 w513829 (fun i => E.ℛ.w293067 (a i) (F.w397086 i) (F.w110366 i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E w371426 F.m (2 * F.r) F.w826070 F.w819744 a cc (w818103 (Fin F.M)) F.w397086 (fun _ => E.top) F.w110366 W
    (Or.inr rfl) hcard F.w562341 F.w032480 F.m_le_n hfm hgm w438970 w446516 w082701 hts' w741467 hfc hac hcc w731027 w366770
    w513829 hW hres
  rw [hsum] at key
  exact key

end w920300.w541013.w975569

end
