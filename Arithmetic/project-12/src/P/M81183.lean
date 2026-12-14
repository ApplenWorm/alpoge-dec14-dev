module
public import P.M34581
public import P.M97096

public section

noncomputable section
namespace w439130.V.w618655.w798481
open MvPolynomial w439130.V.v878938 w439130.V.v878938.w069332

variable {S : System} {lead : S.B → S.σ}

private def w294510 (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem w969598 (hl : S.w892719 lead) {H : MvPolynomial (S.v810589 lead) ℤ}
    (hH : H ≠ 0) : v089293 S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, w294510 S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [w294510, hl s]
  have key := w631035 (w294510 S lead) hy (rename Subtype.val H)
  have w107972 : (w294510 S lead ∘ Subtype.val : S.v810589 lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [w294510, t.2]
  rw [h0, map_zero, aeval_rename, w107972] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem w207495 (p : MvPolynomial S.σ ℤ) :
    (v089293 S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + w800140 S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (w040571 S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, w800140, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ w040571 S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem w479607 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((v089293 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [v089293, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem w370511 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem w227438 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have w759487 : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le w759487 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem w044061 : w775391 := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, w152520, w954584, w708344⟩
  have w462571 := w227438 hG g
  refine ⟨v089293 S lead (rename Subtype.val H), w969598 hl w152520,
    ⟨⟨_, w022206 hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          w207495 _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans w954584.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans w462571
  · refine (w479607 _ γ).trans ?_
    rw [w370511 Subtype.val_injective]
    calc _ ≤ 2 ^ g := w954584.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans w462571
  · rw [w631035 _ (fun s => hx.2 s), aeval_rename]
    exact w708344

end w439130.V.w618655.w798481
