import P.M25056

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V.w618655 w820376.w552837
open Fintype (card)

namespace w555524

section Laws
variable {ι : Type} (hB : w450958)
include hB

theorem w586498 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem w721313 (i : ι) : v992012 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem w167743 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    v992012 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial ι ℤ) := by
  simpa using w167743 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem w480969 {g : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P) : v992012 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem w996726 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 {g : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem w959303 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, v992012 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : v992012 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact w586498 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : w450958)
include hB

theorem w986408 (κ : w289150 σ s s' r) (hL : κ.w225876 W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    v992012 (W + 2) (κ.w382262 (w107888 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, v992012 1 (Fin.append ((w107888 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact w721313 hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact w002415 hB 1
      · exact w231464 hB 1
  have he : ∀ l, v992012 W ((κ.e l : ℤ) : MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    w167743 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [w289150.w382262]
  split_ifs
  · rw [sub_eq_add_neg]
    exact w996726 hB (w248387 hB (he _) (hcol _))
        (w480969 hB (w248387 hB (he _) (hcol _)))
  · exact w586498 hB (hcol l) (by omega)

theorem w227185 (κ : w289150 σ s s' r) (hL : κ.w225876 W) :
    (∀ i, v992012 ((s + r) * (W + 2 + (s + r))) (κ.v408170 (w107888 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, v992012 ((s + r) * (W + 2 + (s + r)))
        (v015178 (κ.w382262 (w107888 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => w959303 hB _ (w986408 hB κ hL) _ i,
    fun i _ => w959303 hB _ (w986408 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem w118627 (κ : w289150 σ s s' r) :
    v992012 (s' * (1 + s')) (κ.v929462 (w107888 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (v115311 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (w107888 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        w721313 hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem w833840 (κ : w289150 σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    v992012 ((s' + 1) * (1 + (s' + 1))) (lead
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ)
        ((w107888 (σ ⊕ Fin r) s s' r').A l') ((w107888 (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine w959303 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact w721313 hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact w721313 hB _

theorem v818318 [Fintype σ] (κ : w289150 σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.w225876 W) :
    let z := w107888 (σ ⊕ Fin r) s s' r'
    let b := w988167 (s + r) W D l'
    (∀ i, v992012 b (κ.v408170 z i)) ∧ v992012 b (κ.v929462 z) ∧
      (∀ i, v992012 b (κ.v493246 z i).1 ∧ v992012 b (κ.v493246 z i).2.1) ∧
      v992012 b (κ.w464261 z D W l').1 ∧ v992012 b (κ.w464261 z D W l').2.1 := by
  intro z b
  set N := s + r with w902749
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have w476445 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have w688553 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have w169087 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) w169087
  obtain ⟨w755944, w159613⟩ := w227185 (r' := r') hB κ hL
  have w313712 : v992012 b (1 : MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ) := w002415 hB b
  have hx : ∀ l, v992012 b (z.x l) := fun l => w586498 hB (w721313 hB _) h1
  refine ⟨fun i => w586498 hB (w755944 i) hP, w586498 hB (w118627 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨w313712, w313712⟩
    · exact ⟨hx l, w313712⟩
    · exact ⟨w313712, hx l⟩
    · exact ⟨w231464 hB b, w313712⟩
    · refine ⟨?_, w586498 hB (w755944 _) hP⟩
      dsimp only [w289150.v493246]
      split_ifs
      · exact w586498 hB (w159613 _ _) hP
      · exact w231464 hB b
    · refine ⟨w586498 hB (w248387 hB (g := W) ?_ (w833840 hB κ a l)) w476445,
        w586498 hB (w118627 hB κ) hbase⟩
      split_ifs
      · exact w167743 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact w002415 hB W
    · refine ⟨?_, w586498 hB (w755944 _) hP⟩
      dsimp only [w289150.v493246]
      split_ifs
      · exact w231464 hB b
      · exact w586498 hB (w159613 _ _) hP
    · exact ⟨w313712, w313712⟩
    · refine ⟨w586498 hB (w755944 _) hP,
          w586498 hB (w248387 hB (g := N) ?_ (w755944 _)) w688553⟩
      split_ifs
      · have h := w167743 hB (ι := v115311 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact w002415 hB N
  · have w728137 := ((hB (v115311 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => w721313 hB _).2
    rw [Finset.card_univ, hN] at w728137
    exact w586498 hB (w248387 hB (w266155 hB w728137 D)
        (w266155 hB (w755944 _) l')) w169087
  · exact w586498 hB (w266155 hB (w755944 _) l') hden

end w555524

theorem w922357 : w555524 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact w555524.v818318 hB κ D l' (by omega) hN hL

end w403962.w820376.v477383
