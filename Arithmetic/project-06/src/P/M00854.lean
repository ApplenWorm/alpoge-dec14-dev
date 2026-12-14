module
public import P.M04412
public import P.M67488

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 Polynomial w439130.V.v748001

namespace w395872

theorem w947480 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S) (N c n : ℕ)
    (hN : g.natDegree ≤ N) (hg : ∀ k, w130144 p K n x c (g.coeff k)) (w432456 : g.eval θ = 0)
    (hu : u * ((derivative g).eval θ).coeff 0 = 1) (hθ : w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : w130144 p K n x c (WittVector.teichmuller p u)) : w130144 p K n x (w474531 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := w953084 p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z → w130144 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have w249691 : ∀ a : ℕ, w130144 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have w884406 : ∀ {a : ℕ} {z : WittVector p S}, w130144 p K n x a z → ∀ m : ℕ,
      w130144 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have w902800 : ∀ {a : ℝ} {y : S}, y ∈ w714333 p K n x a → ∀ m : ℕ, y ^ m ∈ w714333 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact w527294 _ _ _ _ ih hy
  have w903930 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, w130144 p K n x C (f k)) →
      w130144 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (w130144 p K n x C) (fun a b ha hb => (w333668 C a b ha hb).1) (w249691 C) hf
  have w284404 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := w902800 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ w714333 p K n x (w474531 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show w474531 N c 0 = c from rfl]
      exact h1
    | succ i =>
      have w800715 : w130144 p K n x (w474531 N c i) (w130215 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [w130215, WittVector.coeff_mk, hli, ite_true]
          exact mono (by gcongr; exact_mod_cast w726324 N c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [w130215, WittVector.coeff_mk, hli, ite_false]
          exact Submodule.zero_mem _
      have w107972 : w130144 p K n x (c + N * w474531 N c i : ℕ) (g.eval (w130215 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine w903930 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact w704790 (by gcongr) (mulI _ _ _ _ (hg k) (w884406 w800715 k))
      have w469651 := w233931 (j := i + 1) g θ (by omega)
      rw [w432456] at w469651
      simp only [WittVector.zero_coeff] at w469651
      have hunit : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hcomp : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * w469651.symm - θ.coeff (i + 1) * hunit
      rw [hcomp]
      refine Submodule.neg_mem _ ?_
      have w728137 := w527294 _ _ _ _ (w284404 (i + 1) hj) (w107972 (i + 1) hj)
      refine mono ?_ w728137
      have hb : c + (c + N * w474531 N c i) ≤ w474531 N c (i + 1) := by
        show _ ≤ 2 * c + (N + 1) * w474531 N c i
        nlinarith [Nat.zero_le (w474531 N c i)]
      calc _ = ((c + (c + N * w474531 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast w726324 N c hj.le) (main j hj)

theorem w360722 (N c j : ℕ) : w474531 N c j + c ≤ 2 * (N + c + 3) ^ (j + 1) := by
  induction j with
  | zero => show c + c ≤ 2 * (N + c + 3) ^ (0 + 1); rw [zero_add, pow_one]; omega
  | succ j ih =>
    show 2 * c + (N + 1) * w474531 N c j + c ≤ 2 * (N + c + 3) ^ (j + 1 + 1)
    rw [pow_succ]
    nlinarith [Nat.zero_le (w474531 N c j)]

theorem w095880 {G : ℕ → ℕ} (hG : w767388 G) (N c n : ℕ) : w474531 N c n ≤ G (N + c + n + 1) := by
  have h1 := w360722 N c n
  have hbase : N + c + 3 ≤ N + c + n + 1 + 2 := by omega
  have h2 : (N + c + 3) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (n + 1) := Nat.pow_le_pow_left hbase _
  have h3 : 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (N + c + n + 1 + 2) := by
    calc 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) * (N + c + n + 1 + 2) ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (N + c + n + 1 + 2) ^ (n + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := hG.2 (N + c + n + 1)
  omega

theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem v312080 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact (w331226 hG _).le

theorem w464388 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : G (b + 1) ≤ w126701 G b := by
  have hk : ∀ k, b + k ≤ G^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; have := w331226 hG (G^[k] b); omega
  have h2 : G (b + 1) ≤ G^[2] b := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (w331226 hG b)
  exact h2.trans (v312080 hG b (by have := hk 99; omega))

end w395872

open w395872 in
theorem w474198 : w395872 := by
  intro G G' w513829 N c n
  refine ⟨w474531 N c n, ?_, ?_⟩
  · calc w474531 N c n ≤ G (N + c + n + 1) := w095880 w513829.1 N c n
      _ ≤ w126701 G (N + c + n) := w464388 w513829.1 _
      _ ≤ G' (N + c + n) := by simpa using w513829.2 (N + c + n)
  · intro p _ K _ _ η S _ _ x g θ u hN hg w432456 hu hθ hu'
    exact w947480 p K η S x g θ u N c n hN hg w432456 hu hθ hu'

end w439130.V.w618655.v477383
