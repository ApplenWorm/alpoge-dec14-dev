import P.M24435
import P.M79974

set_option autoImplicit false
noncomputable section
namespace w399838.w060607
open MvPolynomial

theorem w214441 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem w894628 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R :=
  Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem w400815 (k l R : ℕ) : A k (A l R) = A (k + l) R := (Function.iterate_add_apply _ k l R).symm
theorem w100780 {K σ τ : Type} [CommRing K] {R : ℕ} {P : MvPolynomial σ K} {f : σ → τ} (i : Function.Injective f) (h : v071449 R P) :
    v071449 R (rename f P) := ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
  by_cases c : ∃ u : σ →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := c
    rw [coeff_rename_mapDomain f i]; exact h.2 u
  · rw [coeff_rename_eq_zero f P m fun u e => (c ⟨u, e⟩).elim]; exact w031921 (w008539 (h.2 0))⟩
theorem w831394 {K α β : Type} [Field K] [v405338 K α] [v405338 K β] {T : w385834 K} {R : ℕ} {w w' : T.W} {a a' : α × β}
    (h : Eqv T R w a w' a') : Eqv T R w a.2 w' a'.2 := fun P Q p q => by
  have e : ∀ (a : α × β) (P : MvPolynomial (v405338.ι K β) K), ev a.2 P = ev (K := K) a (rename Sum.inr P) := fun a P =>
    (eval_rename (Sum.inr : v405338.ι K β → v405338.ι K α ⊕ v405338.ι K β) (v405338.e (K := K) a) P).symm
  rw [e, e, e a', e a']
  exact h _ _ (w100780 Sum.inr_injective p) (w100780 Sum.inr_injective q)
theorem w826254 {σ : Type} [Fintype σ] {R : ℕ} {w w' : w864701.W} {a a' : σ → ℂ} (h : Eqv w864701 R w a w' a') {c : ℂ} (k : w123946 R c) {i : σ}
    (e : a i = c) : a' i = c :=
  ((eval_X (f := v405338.e (K := ℂ) a') (i, ())).symm.trans ((h (X (i, ())) (C c) (w913296 (w008539 k) _) (w907492 k)).1
    (((eval_X (f := v405338.e (K := ℂ) a) (i, ())).trans e).trans (eval_C c).symm))).trans (eval_C c)

theorem w897455 (w127315 : K.w403636) (w022064 : K.w210990) : K.w681475 := fun σ _ R U b n d => by
  classical
  have r1 : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have n0 : ∀ R, v811181 ℂ Unit ≤ R := fun R => (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  have n1 : v811181 ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => m.1)
  generalize e : (Finset.univ.filter fun j => x j ≠ 0) = s
  induction s using Finset.strongInduction generalizing x with | _ s ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨w223984, y2, w501625⟩, w822701⟩ := (w127315 Unit (σ → ℂ) R b (n0 R) n1 (fun _ p => p.2 ∈ U ∧ p.2 i = 1 ∧ ∀ j, x j = 0 → p.2 j = 0)
    (fun w a w' a' q h => ⟨d w _ w' _ (w831394 q) h.1,
      w826254 (w831394 q) (by simpa using w511838 (K := ℂ) (c := 1) (by simpa using r1) r1) h.2.1,
      fun j k => w826254 (w831394 q) (w031921 r1) (h.2.2 j k)⟩) () () ((x i)⁻¹ • x)
    ⟨U.smul_mem _ m, inv_mul_cancel₀ hi, fun j k => mul_eq_zero_of_right _ k⟩).1
  have y2 : y i = 1 := y2
  have w501625 : ∀ j, x j = 0 → y j = 0 := w501625
  have w372155 : w436018 ℂ (A 5 R) y := fun j => w758391 (w022064.1 Unit (σ → ℂ) (A 2 R) (le_trans b (w214441 2 R)) (n0 _) (n1.trans (w214441 2 R)) () y
    (fun j => Empty.elim j) w822701 j) ((w400815 1 2 R).trans_le (w894628 (by omega) R))
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ ?_ _ (sub_mem m (U.smul_mem _ w223984)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w223984, w372155⟩))
  subst e
  refine (Finset.ssubset_iff_of_subset fun j k => ?_).2 ⟨i, by simpa using hi, by simp [y2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k ⊢
  exact fun c => k (by simp [c, w501625 j c])

end w399838.w060607
