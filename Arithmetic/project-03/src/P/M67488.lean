module
public import P.M67324
public import Mathlib

@[expose] public section

namespace w439130.V.v748001
open w357961 w357961.w560388.w846893 Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w892657 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem w540952 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem w721464 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem w998058 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def w130215 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def w089507 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem w652039 (a : WittVector p S) (j : ℕ) : w130215 a j + w089507 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp

theorem w049379 (a : WittVector p S) (j : ℕ) :
    w089507 a j = (⇑WittVector.verschiebung)^[j] ((w089507 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [w089507, WittVector.coeff_mk, hi]

theorem w149545 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      w130215 y j + (⇑WittVector.verschiebung)^[j] ((w089507 y j).shift j + e) := by
    rw [iterate_map_add, ← w049379, ← add_assoc, w652039]
  rw [hsum, WittVector.coeff_add_of_disjoint, w540952, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [w130215, w089507, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (w892657 _ hi)
    · exact Or.inl (by simp [w130215, WittVector.coeff_mk, hi])

theorem w814017 (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem w233931 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (w130215 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have w522544 : (w089507 θ j).coeff 0 = 0 := by simp [w089507, WittVector.coeff_mk, hj]
  have hd : ((w089507 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, w089507, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (w130215 θ j) (w089507 θ j)
  have key : g.eval θ = g.eval (w130215 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (w130215 θ j) + k * w089507 θ j) *
        (w089507 θ j).shift j) := by
    rw [← w721464, ← w049379]
    conv_lhs => rw [← w652039 θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (w130215 θ j) + k * w089507 θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, w522544, mul_zero, add_zero]
    exact w814017 _ (by simp [w130215, WittVector.coeff_mk, hj])
  rw [key, w149545, WittVector.mul_coeff_zero, w998058, hd, hw]

end Witt

def w474531 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * w474531 G c j

theorem w726324 (G c : ℕ) : Monotone (w474531 G c) :=
  monotone_nat_of_le_succ fun j => by
    show w474531 G c j ≤ 2 * c + (G + 1) * w474531 G c j
    nlinarith [Nat.zero_le (w474531 G c j), Nat.zero_le G]

theorem w271873 (hs : w800262) : w321566 := by
  intro G c n
  refine ⟨w474531 G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg w432456 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, w527294, -, int, w333668, mulI, -⟩ := hs p K n η S x
  have w704790 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → w130144 p K n x a z → w130144 p K n x b z := by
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
  have hu0 : ∀ j < n, u ^ p ^ j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := w902800 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ w714333 p K n x (w474531 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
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
          exact mono (by gcongr <;> exact_mod_cast w726324 G c (show l ≤ i by omega)) (ih l hli hl)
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
      have w671225 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (w130215 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * w759487.symm - θ.coeff (i + 1) * hD
      rw [w671225]
      refine Submodule.neg_mem _ ?_
      have hm := w527294 _ _ _ _ (hu0 (i + 1) hj) (w000881 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * w474531 G c i) ≤ w474531 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * w474531 G c i
        nlinarith [Nat.zero_le (w474531 G c i)]
      calc _ = ((c + (c + G * w474531 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast w726324 G c hj.le) (main j hj)

theorem w363366 : w321566 := w271873 w953084

end w439130.V.v748001
