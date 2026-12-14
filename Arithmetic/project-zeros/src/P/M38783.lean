module

public import P.M18644
public import P.M93675
public import P.M27330
public import P.M58656
public import P.M14095

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857


variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

open Classical in
theorem w767866 (S : w911996 D) (hW : w883580.w356041) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {a : ℝ≥0} (ha : 0 < a)
    (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, w883580.w849085 n (b β)) (hc : ∀ β, w883580.w849085 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ v383305 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (s : ℤ) :
    v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
        (OnePoint.some (s : ZMod p)) =
      w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have h1 : w935304 (OnePoint.some (1 : ZMod p)) = 1 := by
    show (((1 : ZMod p).val : ℕ) : ℤ) = 1
    rw [ZMod.val_one]
    rfl
  have h2 : w935304 (OnePoint.some (2 : ZMod p)) = 2 := by
    have : (2 : ZMod p).val = 2 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((2 : ZMod p).val : ℕ) : ℤ) = 2
    rw [this]
    rfl
  have h3 : w935304 (OnePoint.some (3 : ZMod p)) = 3 := by
    have : (3 : ZMod p).val = 3 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    show (((3 : ZMod p).val : ℕ) : ℤ) = 3
    rw [this]
    rfl
  have hK : ∀ β i j μ, w631223 r (b β) (c β) i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ :=
    fun _ _ _ _ => rfl
  have w138854 : ∀ β i j μ, w604572 r a (b β) (c β) i j μ =
      c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal * b β j μ := fun _ _ _ _ => rfl
  have hN : w225675 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, w225675 (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    w146217.w276487 S hW hn hp hrp w512847 ha b c hb hc hb01 hbs hcb (fun β => w631223 r (b β) (c β))
      (fun β => w604572 r a (b β) (c β)) hK w138854 w935304 h1 h2 h3 s
  have hP : ∀ β, w225675 (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ w530770 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) := fun β =>
    w146217.w617521 S hW hn hp hrp w512847 ha b c hb hc hb01 hbs hcb (fun β => w631223 r (b β) (c β))
      (fun β => w604572 r a (b β) (c β)) hK w138854 w935304 h1 h2 h3 s β
  have hB : w225675 (w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, w225675 (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 :=
    w146217.w379419 S hW hn hp hrp w512847 ha b c hb hc hb01 hbs hcb (fun β => w631223 r (b β) (c β))
      (fun β => w604572 r a (b β) (c β)) hK w138854 s
  have hI : ∑ β, w530770 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ≤ w530770 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) (w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) :=
    w357961.w080701.w667358 _ Finset.univ _
  have hS : ∑ β, w225675 (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ w530770 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) (w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) :=
    (Finset.sum_le_sum fun β _ => hP β).trans hI
  have hd : dist (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) (w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 ≤ 0 := by
    rw [w903466.v758105]
    linarith
  have h0 : dist (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
      (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v))
      (OnePoint.some (s : ZMod p))) (w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} (fun v => w381257 Finset.univ fun β => w085783 S n (a • w631223 r (b β) (c β)) (fun ω => Z ω β) (w935304 v)) (OnePoint.some (s : ZMod p))) (y := w381257 Finset.univ fun β => w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s)]) dist_nonneg
  exact dist_eq_zero.mp h0

end w920300.v493898
