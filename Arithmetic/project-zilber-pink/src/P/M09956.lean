import P.M01950
import P.M79974
import P.M56126

set_option autoImplicit false
namespace w399838.Z.w337339
open w810138.w250134 MvPolynomial w056784.w023567
open w299695 (w731930)

theorem v728589 {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem w220534 {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem w383189 : w299560 := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (w299695.w765902 3 _).trans (g _)
  have w774495 : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (w774495 n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (w028654 ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, w775686 (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, w382937⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => w220534 (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := w256633 st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, w017588 h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := w382937 _ (w077934 (w913444 h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (v728589 (w774495 i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ w802353 Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem w301140 (k R : ℕ) : w731930 k (R + 1) ≤ w060607.w857491^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (w060607.v049081 (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact w060607.v049081 (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem w147913 : w636366 := fun k _ s R w z b l ⟨Q, w087246, w105579, w358612⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ w802353 some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at w105579 w358612
  have c : w151962 (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => w220534 (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (w172155.v527400 _ _ _ _ p).1)),
      Option.rec (w943200.mono w087246 R.le_succ) fun a => (w802456 none (some a)).mono (by omega),
      Option.rec w105579 fun a => by simp [w802353], Option.rec w358612 fun a => by simp, fun _ => rfl⟩
  have := (w228282.w642562.w231710.w100778 _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((w301140 12 R).trans (w060607.w461592 b))) (add_nonneg (w846707 _) zero_le_one)))
  rw [w228282.w642562.w231710.w877789, div_le_iff₀ v778051, w228282.w642562.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ v778051.ne'] at this
  exact this

end w399838.Z.w337339
