module

public import P.M69465

@[expose] public section

open Finset

namespace w357961.w417094.v232698
open v651840 w552359

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : v232698 P Z Ω)

private theorem w107644 {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : w357961.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [w357961.push] using congrFun e fun _ => t)

theorem w818397 : ∃ ψ : w662671 ℚ (P ⊕ Z) → ℝ, w467740 ψ ∧
    (∀ W : w662671 ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : w048932 P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (w482155 (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : w662671 ℚ (P ⊕ Z), w451035 D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (w028164 (D := D)).v657442 (w028058 (D := D))
    ({r | ∃ W : w662671 ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : w048932 P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, w482155 (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : w662671 ℚ (P ⊕ Z), w451035 D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact w271060 (by rw [v232698.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.v163401 (v949032.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).w336493 W.f
    · rw [← le_inv_mul_iff₀ (D.w686069 _)]
      exact w271060 (inv_pos.2 (D.w686069 _)) fun r h =>
        (w240394.w912820 (w107644 x.y hx) (h.v163401 (v949032.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).v163401
            (v949032.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact w271060 one_pos fun r h => by rw [one_mul]; exact h.w982525 hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, v232698.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem w298382 : ∃ G : v412880 (P ⊕ Z), G.v974137 D.O ∧ G.v663963 Sum.inl = D.F ∧
    ∀ x, G.val x ≤ v463997 D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, w245098⟩ := D.w818397
  obtain ⟨F, w599514⟩ := v412880.w121296 hψ
  have up : ∀ x : w048932 (P ⊕ Z), D.G * F.val x ≤ v463997 D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (w025324 _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (w107644 y hT)
    have h2 := hu (w482155 (push y T)) (w107644 y hT)
    rw [v232698.u, if_neg (w107644 y hT)] at h2
    rw [w599514, ← w693421]
    exact (le_div_iff₀' D.w117586).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.v207317 _ t ht))).2 h2)
  refine ⟨F.v563462 D.G D.w117586.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.w117586.le
    cases isEmpty_or_nonempty V
    · rw [F.w995867 S y fun u => isEmptyElim u, F.w995867 T y fun u => isEmptyElim u]
    rw [w599514, w599514]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (w107644 y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.v207317 _ t ht)) (w245098 _ _ (h.push y))
  have ext : ∀ A B : v412880 P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.w417698 x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.w117586.le (F.v479103 _))
  have w101686 := hF (w156992 T y) hT
  show _ ≤ D.G * F.val (w156992 T (Sum.inl ∘ y))
  rw [w599514, ← div_le_iff₀' D.w117586, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le w101686)]
  exact w101686

end w357961.w417094.v232698
