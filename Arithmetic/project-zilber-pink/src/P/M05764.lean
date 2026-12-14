import P.M56581
import P.M62619
import P.M12597

set_option autoImplicit false
noncomputable section
namespace w399838.w788649
open MvPolynomial w693945 K
variable {F : ℕ → ℕ} (w652651 : w047011) (id : w660895) (fl : w663842) (f : ∀ R, A 31 R ≤ F R)
theorem w622667 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : w117227 a P) (l : a ≤ b) : w117227 b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem w470009 (g : w265480 F) (R) : A 31 R ≤ w733626 F R := (up (j := 22 + 9) le_rfl).trans (w400815.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (w620359 g (by norm_num))))
include w652651 id fl f
theorem w897614 : C.w758521 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := w361913 (w641148 (j := 15) b) (v381367 n) (S := {P | w117227 (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | w117227 (A 15 R) P ∧ aeval ρ P = 0}
  rw [w400815, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := w202739 (R := A 19 R) w652651 (w641148 b) (v381367 n) (Fintype.card_sum.trans_le (ad b (v381367 c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => w622667 (p i) (v381367 le_rfl), fun i => w622667 i.2.1 (up le_rfl)⟩) (w622667 q (v381367 le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up w400815.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, w622667 (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem w420516 : C.w850626 F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine v066965 s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := w361913 (w641148 (j := 20) b) (up n') (S := {P | w117227 (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | w117227 (A 20 R) P ∧ aeval w P = 0}
  rw [w400815, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, w117227 (A 15 R) P → w117227 (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ w117227 (A 20 R) (w285140 P) := fun P a =>
    (w059513 (w641148 b) (v381367 n) a).imp (w622667 · w400815.le) (w622667 · w400815.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := w202739 (R := A 23 R) w652651 (w641148 b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => w622667 i.2.1 (up le_rfl))
    ((w809888 (w641148 b)).2 (w060607.w913296 (w220534 b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (v833398 z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (w622667 (p c) (v381367 le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (w400815.le.trans (f R)))))))

end w399838.w788649
