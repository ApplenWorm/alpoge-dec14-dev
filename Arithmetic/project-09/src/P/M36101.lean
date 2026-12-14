module
public import P.M04412
public import P.M67488

@[expose] public section

namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 w439130.V.v748001 Polynomial

private theorem w947480 (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, w130144 p K n x c (g.coeff k))
    (w432456 : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : w130144 p K n x c (WittVector.teichmuller p u)) :
    w130144 p K n x (w474531 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := w953084 p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z →
      w130144 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have w249691 : ∀ a : ℕ, w130144 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have w884406 : ∀ {a : ℕ} {z : WittVector p S}, w130144 p K n x a z → ∀ m : ℕ,
      w130144 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have w902800 : ∀ {a : ℝ} {y : S}, y ∈ w714333 p K n x a → ∀ m : ℕ,
      y ^ m ∈ w714333 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact w527294 _ _ _ _ ih hy
  have w903930 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, w130144 p K n x C (f k)) → w130144 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (w130144 p K n x C) (fun a b ha hb => (w333668 C a b ha hb).1)
      (w249691 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert w902800 h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ w714333 p K n x (w474531 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have w425588 : w130144 p K n x (w474531 N c i) (w130215 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [w130215, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast w726324 N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [w130215, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have w000881 : w130144 p K n x (c + N * w474531 N c i : ℕ) (g.eval (w130215 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine w903930 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact w704790 (by gcongr) (mulI _ _ _ _ (hg k) (w884406 w425588 k))
      have w759487 := w233931 (j := i + 1) g θ (by omega)
      rw [w432456] at w759487
      simp only [WittVector.zero_coeff] at w759487
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have w671225 : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * w759487.symm - θ.coeff (i + 1) * hD
      rw [w671225]
      refine Submodule.neg_mem _ (mono ?_ (w527294 _ _ _ _ (hu0 (i + 1) hj) (w000881 (i + 1) hj)))
      have hb : c + (c + N * w474531 N c i) ≤ w474531 N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * w474531 N c i
        nlinarith [Nat.zero_le (w474531 N c i)]
      calc _ = ((c + (c + N * w474531 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast w726324 N c hj.le) (main j hj)

private theorem w620442 (N c : ℕ) : ∀ j, w474531 N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [w474531]
  | j + 1 => by
    have ih := w620442 N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * w474531 N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * w474531 N c j)]

private theorem w095880 (N c n : ℕ) :
    w474531 N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (w620442 N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem w474198 : w395872 := by
  rintro G G' ⟨⟨-, hG⟩, w513829⟩ N c n
  have w759487 : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨w474531 N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    w947480 N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le w759487 (by omega : 1 ≤ 99) b))
  calc w474531 N c n ≤ G b := (w095880 N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ w126701 G b := Function.monotone_iterate_of_id_le w759487 h1 b
    _ = w126701^[1] G b := rfl
    _ ≤ G' b := w513829 b

end w439130.V.w618655.v477383
