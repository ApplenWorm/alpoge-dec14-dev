import P.M74841
import P.M23488
import P.M98778
import P.M84070

section

noncomputable section
namespace w439130.w966260.Loc.v686540
open Polynomial w357961 w357961.w560388.w846893 w439130.V.v748001

def w179519 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, w130144 p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        w130144 p K n x c (WittVector.teichmuller p u) →
    w130144 p K n x c' θ

theorem w699659 (hs : w800262) (G c n : ℕ) : w179519 G c n (w474531 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg w432456 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := hs p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z →
      w130144 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have w249691 : ∀ a : ℕ, w130144 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have w884406 : ∀ {a : ℕ} {z : WittVector p S}, w130144 p K n x a z → ∀ m : ℕ,
      w130144 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have w902800 : ∀ {a : ℝ} {y : S}, y ∈ w714333 p K n x a → ∀ m : ℕ,
      y ^ m ∈ w714333 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact w527294 _ _ _ _ ih hy
  have w903930 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, w130144 p K n x C (f k)) →
      w130144 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (w130144 p K n x C) (fun a b ha hb => (w333668 C a b ha hb).1)
        (w249691 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := w902800 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ w714333 p K n x
      (w474531 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show w474531 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have w425588 : w130144 p K n x (w474531 G c i) (w130215 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [w130215, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast w726324 G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [w130215, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have w000881 : w130144 p K n x (c + G * w474531 G c i : ℕ) (g.eval (w130215 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine w903930 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact w704790 (by gcongr) (mulI _ _ _ _ (hg k) (w884406 w425588 k))
      have w759487 := w233931 (j := i + 1) g θ (by omega)
      rw [w432456] at w759487
      simp only [WittVector.zero_coeff] at w759487
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have w671225 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * w759487.symm - θ.coeff (i + 1) * hD
      rw [w671225]
      refine Submodule.neg_mem _ ?_
      have hm := w527294 _ _ _ _ (hu0 (i + 1) hj) (w000881 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * w474531 G c i) ≤ w474531 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * w474531 G c i
        nlinarith [Nat.zero_le (w474531 G c i)]
      calc _ = ((c + (c + G * w474531 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast w726324 G c hj.le) (main j hj)

end w439130.w966260.Loc.v686540
