module

public import P.M35676
public import P.M27115
public import P.M53633
public import P.M93322
public import P.M34415
public import P.M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w655309 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 (w262893.w425992 F ⊞₂ F.w653813)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (F.w653813)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := w202097.flat hH
  obtain ⟨c₂, h₂⟩ := w202097.small hH
  obtain ⟨c₃, h₃⟩ := w202097.w560302 hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.v364617 (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.v364617 c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.v364617 c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, w209780, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have w671926 : E.A ≠ 0 := by
    have hβ := E.g.w751549
    have w512847 : (0 : ℝ) < E.Z := by linarith [E.w472339]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ w512847)).ne'
  have hR' : ∀ i, w202097.w603824 F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [w202097.w603824, dif_neg hi]
      exact w209780.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, w381257 (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using w209780.zero
    | succ n ih =>
      rw [w368836.w447227 w209780 (fun i _ => hu i)]
      exact w209780.box _ ih _ (hu n)
  have w326185 : ∀ j, w202097.w344057 F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.w653813 ∈ 𝒦 := w209780.smul _ _ hτ
  have w812489 : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := w368836.w703333 w209780 hx hy w209780.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, w202097.w344057 F j = w202097.w603824 F j ⊞₂ w202097.w344057 F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold w202097.w344057
    rw [hn, hn', w368836.w179350 w209780 (fun i _ => hR' _), zero_add]
    congr 1
    apply w368836.w660159
    intro i _
    congr 1
    omega
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.w713121
  have key : E.S.b F.B (E.S.v885041 (E.A • (w202097.w344057 F 0 ⊞₂ (E.A)⁻¹ • F.w653813))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.v885041 (E.A • (w202097.w344057 F F.S.r ⊞₂ (E.A)⁻¹ • F.w653813))) :=
    w202097.w120025 E.indep F.B hB F.S.r (w202097.w603824 F) (w202097.w603824 F) (w202097.wt F)
      (fun j => E.S.v885041 (E.A • (w202097.w344057 F j ⊞₂ (E.A)⁻¹ • F.w653813)))
      (fun j hj => w202097.w439389 E F j hj) hw hap
      (fun j hj => by
        show E.S.v885041 (E.A • (w202097.w344057 F j ⊞₂ (E.A)⁻¹ • F.w653813)) =
          E.S.v885041 (E.A • (w202097.w603824 F j ⊞₂ (w202097.w344057 F (j + 1) ⊞₂ (E.A)⁻¹ • F.w653813)))
        rw [hsplit j hj, w812489 _ _ _ (hR' j) (w326185 _) ht])
      (fun j _ => rfl)
  have err := w202097.w650926 k E hk F.S.r w449104
  have hlast : E.A • (w202097.w344057 F F.S.r ⊞₂ (E.A)⁻¹ • F.w653813) = F.w653813 := by
    simp [w202097.w344057, smul_smul, mul_inv_cancel₀ w671926]
  have w623877 : E.A • (w202097.w344057 F 0 ⊞₂ (E.A)⁻¹ • F.w653813) = w262893.w425992 F ⊞₂ F.w653813 := by
    rw [w658576, smul_smul, mul_inv_cancel₀ w671926, one_smul]
    congr 1
    unfold w262893.w425992 w541013.w158919 w202097.w344057
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [w368836.w593050 w209780 (fun i _ => hR' i)]
    apply w368836.w660159
    intro i _
    rw [w202097.w603824, dif_pos i.isLt]
  rw [hlast, w623877] at key
  linarith

end w920300.w541013.w262893

end
