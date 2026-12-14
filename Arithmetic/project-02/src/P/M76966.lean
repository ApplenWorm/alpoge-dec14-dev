import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module
open scoped NNReal Classical

private theorem v767216 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (cl : w325526)
    (P : w877358 k F) : P.val 0 = 0 := (P.v089108 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem w481346 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {P : w877358 k F} {a : F} (h : P.v121985 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.v511322

theorem w246447 : w093803 := by
  intro cl hK L Ω F _ _ _ _ _ b hb _ X S M hM s
  have hV := hM.tow398337
  have K := hK L Ω F b S M.tow815563 hb hV
  induction hn : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro ⟨i₁, hi₁⟩ w005232
  by_contra w713276
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem s).1 w713276
  have side : ∀ x (β : S.w931005), M.Over x β → ((M.sp x).1 ∈ s ↔ β.1 ∈ s) := fun x β h => by
    rcases h with h | h <;> rw [h]
    exact ⟨fun h => by simpa only [S.w460929] using w005232 _ h, w005232 β⟩
  obtain ⟨P₀⟩ := (cl.w807625 L (S.K i₀)).nonempty
  obtain ⟨P₁⟩ := (cl.w807625 L (S.K i₁)).nonempty
  obtain ⟨x₀, hx₀⟩ := hM.w571671 ⟨i₀, P₀⟩
  obtain ⟨y, hy⟩ := hM.w571671 ⟨i₁, P₁⟩
  have off : ∀ x (β : S.w931005), β.1 ∈ s → M.Over x β → x ≠ x₀ := fun x β hβ h e =>
    hi₀ ((side _ _ hx₀).1 (e ▸ (side _ _ h).2 hβ))
  have hp := y.w768506 cl.w477299
  obtain ⟨a₀, h1, h2⟩ := cl.w803016 Ω F {y} x₀ (fun _ => y.v901826) (fun _ => 2)
    (by simpa using (off y _ hi₁ hy).symm)
  replace h1 := h1 y (by simp)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    rw [zero_sub, y.w428718 (neg_ne_zero.2 (y.w211839 cl.w477299)), y.v755959 cl.w633397] at h1
    omega
  have h3 : y.v494659 1 a₀ := by simpa using cl.w252861 _ _ y 1 _ _ (y.w826404 (by norm_num) h1) (Or.inr hp.ge)
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image s (fun i => M.v i a₀) s.toFinite ⟨i₁, hi₁⟩
  obtain ⟨c, hc⟩ := K.scale j a₀ ha₀
  have w942729 : ∀ (x : w877358 Ω F) m, x.v494659 m a₀ → x.v494659 m (c • a₀) := fun x m h => by
    simpa [Algebra.smul_def] using x.w058150 cl.w633397 (x.w133803 cl.w041664 c) h
  have int : ∀ i ∈ s, M.v i (c • a₀) ≤ 1 := fun i hi => by
    rw [← hc, K.smul, K.smul]
    exact mul_le_mul_right (hmax i hi) _
  have hO : ∀ β : S.w931005, β.1 ∈ s → c • a₀ ∈ M.v129527 β := fun β hβ => ⟨fun x hx => w942729 x 0 (by
    by_cases h : x = y
    · exact h ▸ y.w826404 (by norm_num) h3
    · exact h2 x (by simpa using h) (off x β hβ hx)), int _ hβ, int _ (w005232 β hβ)⟩
  have unit : ∀ β : S.w931005, β.1 ∈ s → ∀ x, M.Over x β → (M.v β.1 (c • a₀) = 1 ↔ b (x.val (c • a₀)) = 1) := by
    intro β hβ x hx
    obtain ⟨l, hl⟩ := cl.w596665 L _ (M.red β.1 (c • a₀)) fun P => (hM.value ⟨β.1, P⟩ _ (hO _ hβ)).1
    rw [hb.w548895 ((hM.value β _ (hO _ hβ)).2 x hx), hV.w978195 (int _ hβ), hl,
      β.2.w154774 cl.w633397 cl.w252861 cl.w041664 cl.w701526]
    simp
  have hout : i₁ ∉ {i ∈ s | M.v i (c • a₀) = 1} := fun h => by
    have := (unit ⟨i₁, P₁⟩ hi₁ y hy).1 h.2
    rw [(y.v089108 cl (y.w826404 (by norm_num) (w942729 y 1 h3))).2 (w942729 y 1 h3)] at this
    simp at this
  refine hout (Set.eq_univ_iff_forall.1 (ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sep_subset _ _, fun h => hout (h hi₁)⟩
    s.toFinite) {i ∈ s | M.v i (c • a₀) = 1} rfl ⟨j, hj, hc⟩ fun β hβ => ⟨w005232 β hβ.1, ?_⟩) i₁)
  obtain ⟨x, hx⟩ := hM.w571671 β
  have hx' : M.Over x (S.w224517 β) := hx.symm.imp id fun h => by rw [S.w460929, h]
  exact (unit _ (w005232 β hβ.1) x hx').2 ((unit β hβ.1 x hx).1 hβ.2)

end w439130.w902588.w984841
