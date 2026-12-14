import P.M39409
import P.M13585

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Set w060607 MvPolynomial
attribute [local irreducible] w857491
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : w385834 K} {α β : Type} [v405338 K α] [v405338 K β] {w : T.W} (a : α)
variable (ρ : ∀ w, w287700 (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : v811181 K α ≤ R) (q : v811181 K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * v811181 K β + 14] R) w (a, v405338.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      v405338.e b' j = z ∧ ∀ i, v405338.e (K := K) b i ∈ w025910 (w675108 R a) → v405338.e (K := K) b' i ∈ w025910 (w675108 R a) := by
  have l : v811181 K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show v811181 K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * v811181 K β + 14 = 9 + (7 * v811181 K β + 5) by omega, Function.iterate_add_apply] at h
  have := w461420 ρ o (w560602 le_rfl _) (w560602 (y := ack 4 R) (l.trans (le_trans (by omega) (v799560 le_rfl))) (7 * v811181 K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := v160903 (ρ w) (ρ w) (c w w) (((w230733 R).image _).union (finite_range _)) (v405338.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (v405338.e (K := K) (α := β)).surjective b'
  refine ⟨b', w557443 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (w885135 ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) v130047 _ (up (v121055 (k := 0) (v929462 (.inr ⟨j, by simp, rfl⟩)) (v929462 (.inl (.inr ⟨.inr (), rfl⟩)))) (w560602 o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, v405338.e (K := K) b i) w (a, v405338.e (K := K) b' i) := w557443 l (t.mono (w885135 (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := w907492 (σ := v405338.ι K (α × K)) (w031921 (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [w399838.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, w095265] at s ⊢
  exact this.1 s
theorem w745361 (o : ∀ w, One (T.r w)) : w399838.K.w460388 T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => v122109 (x := (ack 4)^[7 * v811181 K β + 14] R') a (o w) (w560602 (by omega) _)
    (w560602 (x := v811181 K α + 1) (y := ack 4 R') (le_trans (by omega) (v799560 u)) (7 * v811181 K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * v811181 K β + 14] R')) = (ack 4)^[7 * v811181 K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (v865427 (le_refl R) le_rfl).trans (w142267 (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (w142267 (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (v405338.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, v405338.e (K := K) b' j ∈ w025910 (w675108 ((ack 4)^[(7 * v811181 K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, w272860 a fun j => w167747 (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (w560602 le_rfl ((7 * v811181 K β + 16) * s.card)) (v405338.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (w560602 (by omega) _) (w560602 p _) (w560602 q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (w554892 v1 (w560602 le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => w167747 (w560602 le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, v405338.e (K := K) b j ∈ w025910 (w675108 ((ack 4)^[7 * v811181 K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => v405338.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := w514435 (K := K) a (w560602 p (7 * v811181 K β + 16))
  have g := w560602 l (7 * v811181 K β + 16)
  exact ⟨w272860 a fun j => w167747 (n _ (by omega)) (t b h j), (w361913 (w274578 u).1 _ t (v405338.e (K := K) (α := β)).injective.injOn).2.trans
    ((v049081 (v.trans (Nat.le_add_right _ 2)) ((w560602 q _).trans ((w180749 5 _).trans (Nat.le_add_right _ 2)))).trans ((w098987 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (v799560 (le_refl ((ack 4)^[7 * v811181 K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem w180934 : w399838.K.w403636 := w745361 (T := w864701) (fun _ => w647967) (fun _ _ => w340283) fun _ => w156497
end w399838.w419881
