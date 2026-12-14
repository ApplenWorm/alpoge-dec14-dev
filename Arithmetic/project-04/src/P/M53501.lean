import P.M33989
import P.M06916
set_option autoImplicit false

namespace w258468.w008528.W
open MvPolynomial w258468.w008528.w682678
open Fintype (card)

theorem w844389 (lin : w258468.w013658) : w258468.W.w687109 := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => w258468.W.w488775.mono (j := 4)
    (.mul .v952775 (.mul (.pow (.v639272 .v570375) (.v639272 .v570375)) (.pow (.v639272 .v570375) (.v639272 .v570375)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have w253539 : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have w223984 : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have w236842 : ∀ t, (w582664 t N).totalDegree ≤ n ∧ ∀ α, ((w582664 t N).coeff α).totalDegree ≤ n := fun t => w919220.w468006 (by
    rintro (i | i | i)
    exacts [w766565 i, w591178 _ (totalDegree_X i).le, w591178 _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (w582664 t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (w206100 a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → w582664 t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (w582664 t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (w236842 t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (w236842 t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := v036057 (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', w611070, w189500⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨w747348, w583709⟩ := v952775 w253539 (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (w223984 _ _ le_rfl (by omega)))
    (w611070.trans (w223984 _ _ hδ (by omega))) (g1.trans (w223984 _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := v088713 N F F' G hN (fun β => (f2 β).1) (fun β m => ((w189500 β).1 m).trans hδ) (fun β => (g2 β).1) w747348 w583709
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), w582664 t N = C (v424036 F c) * v424036 G (fun α => v424036 F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = v494659 F c z * v494659 G (fun α => v494659 F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (v424036 F c) * v424036 G fun α => v424036 F' (P α)) = v494659 F c z * v494659 G (fun α => v494659 F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, w635550]
      exact congrArg₂ (· * v494659 G · a) (w635550 (RingHom.id k) c z) (funext fun α => w635550 (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => w307637 fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, w841992 δ (v424036 G fun α => v424036 F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * v494659 F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * v494659 F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((v424036 G fun α => v424036 F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (w629876 _ ⟨α, m⟩)).trans_le (w991574 _ fun β => (w189500 β).1)
      · simp [w598952 _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (w644784 (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (w598952 _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [w130823, w629876, w635550, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨v424036 F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← w629876 c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (v424036 G fun α => v424036 F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (v424036 G) (funext fun α => w382350 fun β b => (w189500 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (w382350 fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, w382350 s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end w258468.w008528.W
