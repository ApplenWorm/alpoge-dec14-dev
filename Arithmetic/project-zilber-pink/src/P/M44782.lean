module
public import P.M58773
public import P.M44042
import P.M29250
import P.M29154

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

private lemma w854327 (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma w034936 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J w613442 Kv : Type} (y : J × w383403.w870640 w613442 Kv → F) :
    (∏ κ : Fin (j + 1), if w383403.w263970 a κ n then w682678 y else 1) = w682678 y := by
  obtain ⟨κ, hκ⟩ := w383403.w297718 h
  rcases (show w682678 y = 1 ∨ w682678 y = 0 by unfold w682678 v777704; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

theorem w178979 : ∃ c, ∀ (T W a j k : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card w613442 + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (w767388 : (v188849 T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → w767388 S) ∧
      w777142 (c * 8 ^ j * W * a * (card w613442 + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card w613442 + card Kv + 1))
        (fun x : v188849 T → Q × J × ((Bool ⊕ w613442) ⊕ Kv) → F =>
          v777704 (w767388 fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * w034797 x)
        (w034797 (Q := Q') (J := J') (w613442 := Fin j ⊕ w613442) (Kv := Kv)) := by
  obtain ⟨w246440, hb⟩ := w383403.w278476
  refine ⟨128 * (w246440 + 1) ^ 2, ?_⟩
  intro T W a j k Q J w613442 Kv _ _ _ _ hQ w513829 ha hW w970608 w415066 w553500
  rcases isEmpty_or_nonempty (Q × J) with w713276 | w713276
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine w777142.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert w777142.comp (T := T) (g := w034797 (Q := Empty) (J := Empty) (w613442 := Fin j ⊕ w613442) (Kv := Kv))
      (fun (_ : Q × J × w383403.w870640 w613442 Kv → F) (k : Empty × Empty × w383403.w870640 (Fin j ⊕ w613442) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [w034797, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, w841908, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => w383403.w537436 fun i => ?_
    exact (w713276.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have w436931 : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨w713276.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at w513829; omega
    · exact h
  have w911673 := w854327 j
  choose Q₁ J₁ w529005 w997307 G Z hQ₁ hJ₁ hG w512847 w911481 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J w613442 Kv hQ w513829 ha a0 (hj κ) hW w970608 w553500
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ w246440 * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (w246440 * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = w246440 * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = w246440 * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    w383403.w447665 (Q := Q₁ κ) (J := J₁ κ) (w613442 := w613442) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × w383403.w870640 w613442 Kv) := ⟨(w713276.some.1, w713276.some.2, w383403.v089970)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (w246440 * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (w246440 + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (w246440 + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (w246440 + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have w709062 : card (w383403.w870640 w613442 Kv) ≤ 2 * (card w613442 + card Kv + 1) := by simp; omega
    have w686241 : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ w246440 ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (w246440 * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = w246440 * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ w246440 * (j + 1) * a * (w246440 * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = w246440 ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans w911673
    let r : (Q × J × w383403.w870640 w613442 Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × w383403.w870640 w613442 Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (w246440 * (j + 1) * 2 ^ j * a) × w383403.w870640 (Fin j ⊕ w613442) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine w383403.w183562 (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × w383403.w870640 w613442 Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, w383403.v089970))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × w383403.w870640 w613442 Kv)
          ≤ ∑ _κ : Fin (j + 1), w246440 ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card w613442 + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (w686241 κ) w709062
        _ = 2 * w246440 ^ 2 * (j + 1) ^ 5 * W * a * (card w613442 + card Kv + 1) := by simp; ring
        _ ≤ 2 * w246440 ^ 2 * (64 * 8 ^ j) * W * a * (card w613442 + card Kv + 1) := by gcongr
        _ ≤ 128 * (w246440 + 1) ^ 2 * 8 ^ j * W * a * (card w613442 + card Kv + 1) := by
            rw [show 2 * w246440 ^ 2 * (64 * 8 ^ j) = 128 * w246440 ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := w379299.v227210 fun κ : Fin (j + 1) => (w379299.v376620 (I := Unit) (w911481 κ)).w876644
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × w383403.w870640 w613442 Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (w246440 * (j + 1) ^ 5 * 2 ^ j * W * a * (card w613442 + card Kv + k + 1))
            = w246440 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card w613442 + card Kv + k + 1) := by ring
          _ ≤ w246440 * (64 * 8 ^ j) * W * a * (card w613442 + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (w246440 + 1) ^ 2 * 8 ^ j * W * a * (card w613442 + card Kv + k + 1) := by
            rw [show w246440 * (64 * 8 ^ j) = 64 * w246440 * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [w781523]
        refine w279204 ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc w034797 (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), w682678 (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold w034797
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, w682678 (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, w034797 (Z κ x) := by unfold w034797; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if w383403.w263970 a κ (wt fun i => x g (q, i, w383403.v089970)) then w682678 (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => w512847 κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if w383403.w263970 a κ (wt fun i => x g (q, i, w383403.v089970)) then w682678 (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = w034797 x := by
            unfold w034797
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => w034936 ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le w513829)

end
end w357961.v810778
