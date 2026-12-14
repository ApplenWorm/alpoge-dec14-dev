import P.M47853
import P.M10868
import P.M06449

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w038516
open MvPolynomial w060607
open scoped Classical

theorem proj : w240200 := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.w181628 (j := 1) b (le_trans (by nlinarith) (v032406 R))
  have z := q.w747758 o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ w857491^[3] (w857491^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.w181628 (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply w857491 3 3 _).ge)
  have v := u.trans (w180749 3 _)
  generalize w857491^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ w857491 (w857491 (w857491 L)), x ≤ F^[2] R := w
  have w617143 := fun i => (z.v325187 i).mono le_rfl (w962675 L)
  have w020316 := fun i => ((z.v282541 none).v325187 i).mono le_rfl (v904578 le_rfl (show R ≤ L by omega))
  have d : (v892529 Q p).degree = (v892529 Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, w525832, w525832, Ne, Ne,
      h _ ((w617143 i).v116123 (o.le 2 R) (w _ ((w962675 _).trans (w962675 _))))])
  have n : v892529 Q p = 0 ↔ v892529 Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : v892529 Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, w417379 ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → v892529 Q x ≠ 0 → v892529 Q y ≠ 0 →
      ∀ k ≤ R, (v892529 Q x).roots.toFinset.card ≤ k → (v892529 Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := w528898 Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ w857491 L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (w962675 L)
    simp only [w924053] at e n n' ⊢
    exact v537254 (w447730 ζ R (w857491 L)) .v665726 w617143 w020316 (e x) (e y) (fun M m => h _ ((w447730.det m).v116123
      (w _ ((v904578 c (le_trans (by omega) (w962675 L))).trans (w962675 _)))
      (w _ (v904578 ((Nat.factorial_le c).trans (w414567 _)) (v049081 (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (v892529 Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((w749150 Q x).trans q.v957260))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem w469587 : w233269 := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, w117227 R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := w799618 (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (w417379.w569091 (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem w633584 : w152322 := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ w857491^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := w461592 (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast w693945.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((v032406 x).trans (w369498 h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => w693945.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨w693945.v381367 (l.trans le_add_self), fun i => (K.w891315.w085240 R _ (a i)).1.trans (g 0 R (le_add_self.trans (w180749 _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold w524132 at b; omega
  have q := (w012922 (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => w907492 (w758391 (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact w511838 ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.w891315.w085240 _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end w399838.v999912.w038516
