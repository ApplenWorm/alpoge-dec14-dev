import P.M76460
import P.M51342
import P.M19968

noncomputable section

namespace w439130.w893729.v024315.w459188

open Module w902588 IntermediateField
open scoped NNReal Classical

theorem w078815 (k : w032377) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
    (hB : v696127 L t) {r r' : ℕ} {ν : w267866 L t → (Fin (r + 1) → Ω) → ℝ≥0}
    (hν : ∀ b, v885827 b.1 (ν b) ⊤) (e : Fin r' → Fin (r + 1) → Ω) (N' : v752461 L t) (A : Finset (Fin (r + 1) → Ω))
    (co : (Fin (r + 1) → Ω) → Fin r' → Ω) (w734129 : ∀ v, ∑ i, co v i • e i = v) (hN' : ∀ v ∈ A, ∀ i, co v i ∈ N'.1)
    (τ : w267866 L t → Ω) (hQ : ∀ (b : w267866 L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1)
    (hgen : ∀ (b : w267866 L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)))
    (Con : Finset (w267866 L t × (Fin (r + 1) → Ω))) (w422018 : ∀ x ∈ Con, ν x.1 x.2 = 1) :
    ∀ i ≤ r, ∃ h : Fin i → Fin (r + 1) → Ω,
      (∀ j, ∃ η : Fin r' → Ω, (∀ n, η n ∈ N'.1) ∧ h j = ∑ n, η n • e n) ∧
      ∀ x ∈ Con, w430315 x.1.1 (ν x.1) (Fin.cons x.2 (fun j => (τ x.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω) := by
  have : Infinite L := by
    have := hB.w861047
    infer_instance
  intro i
  induction i with
  | zero => exact fun _ => ⟨Fin.elim0, fun j => j.elim0, fun x hx => w608050 (hν x.1) (w422018 x hx) _⟩
  | succ i ih =>
    intro hi
    obtain ⟨h, hη, w041700⟩ := ih (by omega)
    have hS : ∀ x : Con, ∃ S : Submodule L (A → L), S ≠ ⊤ ∧ ∀ l ∉ S, w430315 x.1.1.1 (ν x.1.1)
        (Fin.snoc (Fin.cons x.1.2 (fun j => (τ x.1.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω)
          (v648556 L Ω (fun q : A => (τ x.1.1)⁻¹ • (q : Fin (r + 1) → Ω)) l) : Fin (i + 1 + 1) → Fin (r + 1) → Ω) :=
      fun x => w038834 (hν x.1.1) (k.w246212.norm Ω _ _ x.1.1.1) (fun c => x.1.1.v179990 c) _
        (hQ x.1.1) (hgen x.1.1) _ (w041700 x.1 x.2) (by rw [Module.finrank_fin_fun]; omega)
    choose S w901280 w269336 using hS
    obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S w901280
    refine ⟨Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)), ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        refine ⟨fun n => ∑ q : A, algebraMap L Ω (l q) * co q n, fun n => ?_, ?_⟩
        · refine N'.1.sum_mem fun q _ => N'.1.mul_mem ?_ (hN' q q.2 n)
          exact N'.1.algebraMap_mem ⟨algebraMap L Ω (l q), L⟮t⟯.algebraMap_mem (l q)⟩
        · simp only [Fin.snoc_last, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.smul_sum, w734129]
      | cast j => simpa using hη j
    · intro x hx
      have h1 := w269336 ⟨x, hx⟩ l (hl ⟨x, hx⟩)
      have h2 : v648556 L Ω (fun q : A => (τ x.1)⁻¹ • (q : Fin (r + 1) → Ω)) l =
          (τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω) := by
        simp only [v648556, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
      have h3 : (fun j => (τ x.1)⁻¹ • Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) j) =
          Fin.snoc (fun j => (τ x.1)⁻¹ • h j) ((τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) :=
        Fin.comp_snoc (fun v => (τ x.1)⁻¹ • v) h _
      rw [h3, Fin.cons_snoc_eq_snoc_cons, ← h2]
      exact h1

end w439130.w893729.v024315.w459188
