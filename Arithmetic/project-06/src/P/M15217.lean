module
public import P.M34581
public import P.M97096

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w439130.V.w618655 w439130.V.v878938 w439130.V.v878938.w069332 w313156 MvPolynomial

namespace w768123

theorem w250630 {G : ℕ → ℕ} (hG : w767388 G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem w227438 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((w250630 h.1 g 98).trans (h.2 g))

theorem w978972 (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem w180612 (D : ℕ) (α : S.σ →₀ ℕ) :
    (w800140 S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [w800140, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ w040571 S, (D - Finsupp.weight (w008706 S) α b) ≤ ∑ _b ∈ w040571 S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (w040571 S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem w207495 (p : MvPolynomial S.σ ℤ) :
    (v089293 S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [v089293]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + w800140 S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (w180612 _ α)

theorem w479607 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((v089293 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [v089293, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem w864954 {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def w295700 (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.v810589 lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem w677080 (hl : S.w892719 lead) (H : MvPolynomial (S.v810589 lead) ℤ) :
    aeval (w295700 S lead) (v089293 S lead (rename Subtype.val H)) = H := by
  erw [w631035 (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [w295700, t.2]
  · intro s
    simp [w295700, hl s]

end w768123

open w768123 in
theorem w044061 : w775391 := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, w152520, w954584, w708344⟩
  have w462571 := w227438 hGG' g
  have w740289 := w978972 g
  refine ⟨v089293 S lead (rename Subtype.val H), ?_, ⟨⟨_, w022206 hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply w152520
    rw [← w677080 hl H, h0, map_zero]
  · refine (w207495 _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans w954584.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := w740289.1.trans w462571
  · intro γ
    refine (w479607 _ γ).trans ?_
    rw [w864954 Subtype.val_injective]
    exact w954584.2.trans (w740289.2.trans w462571)
  · rw [w631035 (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact w708344

end w439130.V.w618655.w798481
