module

public import P.M87576
public import P.M78442
public import P.M46943

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w117373 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : w131897 → w778835 E.w.D F.q,
      w369767 (fun ω => (X₀ ω, fun k => F.w220291 k ω)) →
      E.S.b (E.ℛ.w293067 F.y F.q X₀) (E.w306712 (E.ℛ.w293067 F.v116123 F.q X₀)) + E.S.b F.w660904 (E.w306712 (w244122 F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (w089264 F X₀) (E.w306712 (E.ℛ.w293067 F.v116123 F.q X₀ ⊞₂ w244122 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w625313.w753664 hH κ
  obtain ⟨c₂, h₂⟩ := w625313.w264494 hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨w003997, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.w293067 F.y F.q X₀ with hy
  set u := E.ℛ.w293067 F.v116123 F.q X₀ with hu
  have w756116 : w355524 E.w.toExt {y} {F.w660904} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v w573381 => hA v (by rw [Set.mem_singleton_iff.1 w573381]; exact Set.mem_insert _ _),
      fun v w573381 => hB v (by rw [Set.mem_singleton_iff.1 w573381]; exact Set.mem_insert _ _)⟩
  have w999297 : w355524 E.w.toExt {u} {F.w660904, w244122 F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v w573381 => hA v (by
      rw [Set.mem_singleton_iff.1 w573381]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.w907786 (E.w306712 (u ⊞₂ w244122 F)) = 0 := (E.S.v485645.w453492 (E.A • (u ⊞₂ w244122 F)) (E.A • (u ⊞₂ w244122 F))).2.1
  have hsup : E.S.b y (E.w306712 (u ⊞₂ w244122 F)) + E.S.b F.w660904 (E.w306712 (u ⊞₂ w244122 F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.w660904) (E.w306712 (u ⊞₂ w244122 F)) :=
    E.indep.sup y u w003997 F.w660904 hz w756116 _ hvol hd
  have w880053 : |E.S.b y (E.w306712 (u ⊞₂ w244122 F)) - E.S.b y (E.w306712 u)| ≤ E.A * E.γ :=
    E.indep.w341588 y u w003997 F.w660904 (w244122 F) hz hw hap
  have w551031 : |E.S.b F.w660904 (E.w306712 (u ⊞₂ w244122 F)) - E.S.b F.w660904 (E.w306712 (w244122 F))| ≤ E.A * E.γ :=
    E.indep.drop y u w003997 F.w660904 (w244122 F) hz hw w999297
  obtain ⟨-, hZc, hγ⟩ := hE
  have w610489 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hβ : 0 < E.g.β := E.g.w751549
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ w081952 hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ w857782 (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold w541013.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have w222497 : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w019127]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have w032394 : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos w222497
  have h₁' := (abs_le.1 w880053).1
  have h₂' := (abs_le.1 w551031).1
  show E.S.b y (E.w306712 u) + E.S.b F.w660904 (E.w306712 (w244122 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.w660904) (E.w306712 (u ⊞₂ w244122 F))
  linarith

end w920300.w541013.w415458

end
