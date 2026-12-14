import P.M24435
import P.M79974
import P.M79556

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Set w060607
variable {K : Type} [Field K] {R k : ℕ}
theorem w230733 [CharZero K] (R : ℕ) : {z : K | w123946 R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem w680206 (h : 2 ≤ R) : w840385 fun c => {z : K | w123946 (w857491^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → w123946 (w857491^[c] R) (z : K) := fun c z a =>
    have := h.trans (w180749 c R); w511838 (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨w758391 p (w180749 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using w722621 (i _ (-1) (by simp)) p (h.trans (w180749 _ R)),
    fun b q => ⟨w467931 p q (h.trans (w180749 _ R)), w722621 p q (h.trans (w180749 _ R))⟩⟩
variable {T : w385834 K} {α β : Type} [v405338 K α] [v405338 K β] {w w' : T.W} {a a' : α}
theorem w554892 {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (w172116 p l) (w172116 q l)
theorem w557443 (c : v811181 K α ≤ 2 * R) (h : v364617 (T.r w) (T.r w') (v510590 ((ack 4)^[5] R) (w869194 {z | w123946 R z} (v405338.e a) (v405338.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + v811181 K α + 1 + (R + 1) ^ v811181 K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := v799560 (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (v811181 K α)).trans ((pow_mul 2 _ _).ge.trans
      (v150566 (v865427 (y := ack 4 R) (by omega) (by omega))))
    have := v799560 (v799560 (v799560 b))
    have := v799560 (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (w047497 _ _ p.1 p.2) l) _ (up (w047497 _ _ q.1 q.2) l)
variable (ρ : ∀ w, w287700 (T.r w))
include ρ
theorem w461420 (o : 2 ≤ R) (l : R ≤ k) (c : v811181 K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    v364617 (T.r w) (T.r w') (v510590 k (w869194 {z | w123946 R z} (v405338.e a) (v405338.e a'))) := by
  have b := v799560 (le_refl k)
  have e := v150566 (v865427 (x := 2 * k + 2 + 1) (z := v811181 K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (v405338.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, w123946 (w857491^[4 * 2 ^ ((2 * k + 2 + 1) * (v811181 K α + 2))] R)
      (P.coeff m)) → v071449 ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (w560602 (v150566 (y := ack 4 k) (by omega)) 7), fun m => w758391 (p.2 m)
        ((w098987 _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := w560602 l 4
          omega) (v799560 (v799560 (v799560 (v799560 (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine w506236 _ _ (ρ w) (ρ w') (w680206 o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem w870597 (o : 2 ≤ R) (p : v811181 K α ≤ R) (q : v811181 K β ≤ R) (h : Eqv T ((ack 4)^[7 * v811181 K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * v811181 K β + 14 = 9 + (7 * v811181 K β + 5) by omega, Function.iterate_add_apply] at h
  have := w461420 ρ o (w560602 le_rfl _) (w560602 p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := v160903 (ρ w) (ρ w') (c w w') (((w230733 R).image _).union (finite_range _)) (v405338.e b) Finset.univ _ this
  refine ⟨v405338.e.symm b', w557443 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (w885135 ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (v405338.e.apply_symm_apply b').symm i)⟩]
theorem w444515 : w399838.K.w126738 T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  w870597 ρ c (by omega) p q (w554892 h (w142267 (by omega) (by omega)))
end w399838.w419881
