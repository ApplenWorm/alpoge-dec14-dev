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
variable {R X Λ C T w236689 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype w236689] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → w689164 l) → w654877}

lemma w639788 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    w523590 s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).w996693 (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma w090134 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → w689164 l) → w654877) → Option Λ) (g : ((Λ → w689164 l) → w654877) → Option (Option (Option T)) → F) :
    w523590 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((w825371 v c).w996693 (hst v) sl g).le hs fun _ => rfl

lemma w157505 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    w523590 s fun κ (_ : Unit) => v777704 (w345438 (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact w090134 hst w825371 hs v c (fun _ => none) fun u _ => v777704 (u ≠ 1)
  · exact w639788 hst hs v i fun u => v777704 (u ≠ none)
  · exact w090134 hst w825371 hs v c (fun _ => none) fun _ _ => v777704 ((none : Option T) ≠ none)
  · exact w639788 hst hs v i fun u => v777704 (u.join ≠ none)

lemma w279282 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (w566004 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : w508236 w091031 l (a + 1) J ⊕ U) :
    w523590 s fun κ (_ : Unit) => Sum.elim (w653717 e cd (st v · κ) (op v · κ) cl j) (w566004 (w591572 (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact w090134 hst w825371 hs v c (fun _ => none) fun u _ => w838393 e cd u k
  · exact w090134 hst w825371 hs v c (fun _ => none) fun u _ => w268100 e cd u k
  · exact w090134 hst w825371 hs v c (w120232 e cd · k.1) fun u o => cl (if o = some none then none else w120232 e cd u k.1) k.2
  · exact w090134 hst w825371 hs v c (fun _ => none) fun _ _ => w566004 none k
  · exact w639788 hst hs v i fun _ => 0
  · exact w639788 hst hs v i fun _ => 0
  · exact w639788 hst hs v i fun _ => cl (some i) k.2
  · exact w639788 hst hs v i fun u => w566004 u.join k

lemma w803802 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card w236689 * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (w911673 : card S + card U ≤ q) :
    card ((Σ j, w793557 w236689 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (w236689 × ((w626942 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ w250880 J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have w171591 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card w236689 * card (w626942 J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using v638756 (by omega)).trans
      (by simp))
  have c2 : card (w250880 J M) ≤ card (w626942 J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (v638756 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have w915672 : card w236689 * card (w250880 J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ w420489 c1 (w632640 le_rfl))
  have w905775 : card (Σ j, w793557 w236689 J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have w383179 := le_refl (N * q ^ (10 * 100))
  have w550517 : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have w548892 : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card w236689),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card w236689), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card w236689 * card (w626942 J M) = A, card w236689 * card (w250880 J M) = B,
    card (Σ j, w793557 w236689 J M j) = D at *
  nb

lemma w856266 (hst : ∀ v i, w603024 m (2 ^ m) (st v i)) (w825371 : ∀ v c, w603024 m (2 ^ m) (op v c)) (w513829 : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {w566004 : Option T → U → F}
    (hd : w566004 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card w236689 * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (w911673 : card (w508236 w091031 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (w376869 : 10 ^ 5 ≤ q)
    (w004267 : 2 * N ≤ 2 ^ σ) (w754179 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    w523590 (N * q ^ 1020) fun κ (y : w236689 × (w014574 J M γ w091031 l (a + 1) ⊕ w250880 J M × U)) =>
      y.2.elim (w223229 e cd γ (st · · κ) (op · · κ) cl y.1) fun z => w566004 (w464543 γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have w692714 : 2 ^ J = 2 ^ m * 2 := by rw [w513829, pow_succ]
  have w776937 : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have w171591 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have w512847 : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (w150855 (by omega))
  have w337813 := w463970 (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => w345438 (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (w653717 e cd (st v · κ) (op v · κ) cl j) (w566004 (w591572 (st v · κ) j)))
    (w157505 hst w825371 w512847) (w279282 e cd hst w825371 w512847 cl w566004) (w793557 w236689 J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((w179509 hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) w004267 w754179
  refine (w337813.comp (w523590.v923614 fun y => w523590.w061929 (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (w803802 hγ h3 h5 w911673) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [w223229, w306679, Sum.elim_inl]
    cases w197654 γ (w345438 (st · · κ) (op · · κ)) (w793557 w236689 J M) _
    · rfl
    · simp only [Option.elim_some]
      cases v201439 (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [w464543, w306679, Sum.elim_inr, v640202 hγ _ true]
    cases w197654 γ (w345438 (st · · κ) (op · · κ)) (w793557 w236689 J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases v201439 (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end w357961.v810778.w733118
