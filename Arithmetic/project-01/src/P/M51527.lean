import Mathlib

set_option autoImplicit false
namespace w258468.w338631
def w353116 (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def w236842 (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem w411932 {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (w236842 T n + e + 1) ≤ w236842 T (n + 1) := by
  have l : T + 1 ≤ w236842 T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : w236842 T (n + 1) = 2 ^ T * (w236842 T n + w236842 T n) := by unfold w236842; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem v467638 (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (w353116 c)^[n] δ := Function.id_le_iterate_of_id_le (f := w353116 c) (fun x => show x ≤ w353116 c x by unfold w353116; omega) n δ
theorem w414135 {c : ℕ → ℕ} (h : Computable c) : Computable fun σ => w236842 ((w353116 c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have w857491 := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have w592866 := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (w592866.comp (h.comp w592866)) (.const 2))
  have p : Computable (w353116 c) := ad.comp (h.comp (w592866.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := w592866.comp (w857491.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => w353116 c y) k = (w353116 c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (w353116 c)^[2 ^ σ + 1] (7 * σ + 2) + 1 := w592866.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q => w353116 c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (w857491.comp (.const 2) (mu.comp t n)) t
end w258468.w338631
