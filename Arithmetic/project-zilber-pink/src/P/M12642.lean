module

public import P.M44394

@[expose] public section

namespace w357961.v810778.w733118
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.v509967

variable {l a w091031 : ℕ} {𝓜 : w988684 l} (e : ∀ k, 𝓜.w574571 k ↪ Fin (a + 1)) (cd : 𝓜.w227138 → Fin w091031 → F)
variable {R X Λ C T w236689 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype w236689] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → w689164 l) → w654877}

lemma w639788 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    w523590 s fun κ (_ : Unit) => g (st v i κ) :=
  (w603024.w996693 (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma w090134 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → w689164 l) → w654877) → Option Λ)
    (g : ((Λ → w689164 l) → w654877) → Option (Option (Option T)) → F) :
    w523590 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (w603024.w996693 (w825371 v c) (hst v) sl g).le hs fun _ => rfl

lemma w157505 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    w523590 s fun κ (_ : Unit) => v777704 (w345438 (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact w090134 hst w825371 hs v c (fun _ => none) fun w _ => v777704 (w ≠ 1)
  · exact w639788 hst hs v i fun o => v777704 (o ≠ none)
  · exact w090134 hst w825371 hs v c (fun _ => none) fun _ _ => v777704 ((none : Option T) ≠ none)
  · exact w639788 hst hs v i fun o => v777704 (o.join ≠ none)

lemma w279282 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (w566004 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : w508236 w091031 l (a + 1) J ⊕ U) :
    w523590 s fun κ (_ : Unit) =>
      Sum.elim (w653717 e cd (st v · κ) (op v · κ) cl j) (w566004 (w591572 (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact w090134 hst w825371 hs v c (fun _ => none) fun w _ => w838393 e cd w k
  · exact w090134 hst w825371 hs v c (fun _ => none) fun w _ => w268100 e cd w p
  · exact w090134 hst w825371 hs v c (fun w => w120232 e cd w p.1)
      fun w o => cl (if o = some none then none else w120232 e cd w p.1) p.2
  · exact w090134 hst w825371 hs v c (fun _ => none) fun _ _ => w566004 none u
  iterate 2 exact w639788 hst hs v i fun _ => 0
  · exact w639788 hst hs v i fun _ => cl (some i) p.2
  · exact w639788 hst hs v i fun o => w566004 o.join u

lemma w803802 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card w236689 * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (w911673 : card S + card U ≤ q) :
    card ((Σ j, w793557 w236689 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (w236689 × ((w626942 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ w250880 J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have w652714 : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have w513829 : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (w626942 J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (w250880 J M) ≤ card (w626942 J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : w626942 J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans w652714.le)
  have w325611 : card w236689 * card (w626942 J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card w236689) hP, Nat.mul_le_mul h3 w513829]
  have : card w236689 * card (w250880 J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card w236689) hS, Nat.mul_le_mul_right q w325611]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, w793557 w236689 J M j) = card w236689 * card (w626942 J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card w236689), ← mul_assoc (card w236689), ← mul_assoc (card w236689)]
  nb

lemma w856266 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c))
    (w513829 : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {w566004 : Option T → U → F} (hd : w566004 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card w236689 * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (w911673 : card (w508236 w091031 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (w376869 : 10 ^ 5 ≤ q)
    (w004267 : 2 * N ≤ 2 ^ σ) (w754179 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    w523590 (N * q ^ 1020) fun κ (y : w236689 × (w014574 J M γ w091031 l (a + 1) ⊕ w250880 J M × U)) =>
      y.2.elim (w223229 e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => w566004 (w464543 γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have w511248 : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have w652714 : 2 ^ J = 2 * 2 ^ m := by rw [w513829, pow_succ, mul_comm]
  have w125084 : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul w125084.le w125084.le, Nat.mul_le_mul_right (q * q) w376869])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w337813 := w463970 (q := q ^ 10) _ _ (w157505 hst w825371 hs) (w279282 e cd hst w825371 hs cl w566004)
    (w793557 w236689 J M) hγ (by simp; omega) (fun j => by simpa using (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans w511248) (by rw [Fintype.card_sum]; omega) (h7.trans w511248) (w376869.trans w511248) w004267 w754179
  let r : w236689 × (w014574 J M γ w091031 l (a + 1) ⊕ w250880 J M × U) →
      (Σ j, w793557 w236689 J M j) × Bool × Fin (2 ^ J * γ + 1) × (w508236 w091031 l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (w523590.comp w337813 (w523590.v923614 fun y => w523590.w061929 (κ := Unit) (fun _ => r y) fun w => w ())).le
    (w803802 hγ h3 h5 w911673) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, w223229, w464543, w306679, Sum.elim_inl, Sum.elim_inr, v640202 hγ _ true] <;>
    cases w197654 γ (w345438 (st · · κ) (op · · κ)) (w793557 w236689 J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases v201439 (w345438 (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end w357961.v810778.w733118
