module
public import P.M41975
public import P.M44968
public import P.M14505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w775264.w626059 {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (w573381 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (w837062 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881)) {τ : ℝ} (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : w775264 p n H N' v w651553 w479881 τ) {K : Type} [Field K] (W : w058570 K) :
    dist (w851296 W (w932078 H N' v)) (w851296 W (v908891 L.E₁ L.R)) ≤ 2 * w001460 τ (2 * Real.log (H * N') + 2) ∧
      dist (w851296 W (w932078 H N' (v + p)))
        (w851296 W (v908891 (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * w001460 τ (2 * Real.log (H * N') + 2) ∧
      dist (w851296 W (w886509 (w000129 H N'))) (w851296 W fun o => (L.E₁ o, w479881 o, L.R o, L.R' o)) ≤
        2 * w001460 τ (2 * Real.log (H * N') + 2) := by
  have w950742 : (H' : ℤ) ≤ H := by exact_mod_cast w837062
  have w152520 : (0 : ℤ) ≤ H := by positivity
  have w231329 : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * w910283 p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have w291978 : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact w749034 W hH hN (w151757 H N' v) (w356265 hH hN hv1) (E := L.E₁) (R := L.R)
      (v724198.w863886 L.w405995.1 (v724198.w307206 ()) fun t _ => (t.1, t.2.2.1)) hc w242663 L.dec
  · exact w749034 W hH hN (w151757 H N' (v + p)) (w356265 hH hN w291978)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (v724198.w863886 L.w405995.1 (v724198.w307206 ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc w242663
      L.w952105
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (w886509 (w000129 H N')) := ⟨w000129 H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, w479881 o, L.R o, L.R' o) :=
      v724198.w863886 L.w405995.1 w943045.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have w463900 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := w444771 hM hk
      push_cast at this
      exact this
    refine w460648 W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) w242663 hf hg (w463900 _ ?_) (w463900 _ ?_)
    · rw [Finset.card_univ, w443948 hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * w910283 p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (w910283 p n H N' * w910283 p n H N'))
          = (p ^ (n + 1) * w910283 p n H N') * (p ^ n * w910283 p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end w883580
