import P.M73029
import P.M64586

namespace w595962

open w242173.K w242173.K.w561525 MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem w884518.w067270 (h : w421579 Ω) (hF : w884518 N Ω k F) (hG : w884518 N Ω k G) (a : V (Fin g)) :
    w884518 N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = v159054 k a F x * v159054 k (-a) G x := by
    rw [v159054, v159054, mul_mul_mul_comm, ← w958366, ← neg_one_smul ℝ a, w370283, neg_one_smul, ← sub_eq_add_neg]
    simp [w287139]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, f670928⟩ := hF.w499379.v159054 h a
    obtain ⟨q, hq, eq⟩ := hG.w499379.v159054 h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [f670928, eq, mul_mul_mul_comm, ← w958366]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), v159054, v159054, v159054, mul_mul_mul_comm, ← w958366,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, w668331, w668331,
      w542873]
    congr 2
    push_cast
    ring

theorem w884518.w977400 (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : w884518 N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (w971493 h hN N₀ ((J - s.1) • a - s.1 • a))
  have := w884518.v728609 h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.w067270 h (mul_one k ▸ (w727009 h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def v880516 (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem w867674.w712243 {L : Type} [Field L] (o : w867674 g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (w529675 (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < v880516 g N k, eval (v779970 N o.Ω (j • o.a)) Q = 0) (x) : eval (v779970 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((w960212 o.w499241 hN id hQ).w977400 o.w499241 hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end w595962
