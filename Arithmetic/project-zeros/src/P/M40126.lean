module

public import P.M62864
public import P.M84683
import P.M07064

@[expose] public section

open Finset

namespace w357961.v816579.w410888
open w080086

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → v297605} {hm : v879065 κ → Λ}
  {L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ} {H : ℝ}

def w412471 (u J : ℕ) (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (w651222 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      w983708 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        w476846 (H ^ k) (R P) (w372561 w575383 fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem w300903 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (w734129 : w704956 pos hm h)
    (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : w412471 u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → w624524 (κ * h) k}
    (hτ : τ ∈ w403448 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (w379801 (κ * h) → Fin (u * k + 1)) → (v879065 (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      v108763 L (τ 0) = ∑ P, R P ∧
      ∀ P, w476846 ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ w387122) (R P)) (w857491 n (w857491 β (w755032 pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : w379801 (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => v923275 fun s => R s (P s),
    (congrArg v923275 (funext fun s => (hR s).1)).trans (w542284 _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (w515792 hpos w734129 _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).w125422 (w019502 _ n β).1
    have hX := w289836 (g := κ * h) hu w632629 w513829 hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := v319376 (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have w745764 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left w745764 hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(v923275 (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := w807493 _ x
      _ ≤ ∏ _s : w379801 (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem w630841 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (w734129 : w704956 pos hm h) (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : w412471 u J L H) {e b : ℝ}
    (hL : v265048 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    w118812 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (w857491 n (push hm (v094498 κ (Fin (2 ^ u))))) (w857491 n (w857491 β (w755032 pos u))) := by
  obtain ⟨r, hr⟩ :=
    w421486 (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, w512847⟩ :=
    v891008 L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : w403448 (κ * h) k 1 _ _ =>
    w300903 hpos hh w734129 hu w632629 w513829 hH hβ hk hE τ.2
  refine ⟨_ × (w379801 (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (w387122 e)) j (w387122 e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (w387122 e)) j (w387122 e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (w356815.sub' (fun _ (w : Fin n → v879065 κ → Fin (2 ^ u)) e => r e (fun j => w j (w387122 e)) 0)
      fun _ => rfl).w214213 ((hR i.1).2 i.2).1
  · have h1 := w512847 fun e => r e fun j => x (hm (w387122 e)) j (w387122 e)
    rw [one_mul, ← sum_coe_sort (s := w403448 (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (w857491 n (push hm (v094498 κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [w127807, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem w549885 [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (w734129 : ∀ h, 0 < h → w704956 pos hm h) (hu : 300 ≤ u) (w632629 : 0 < J)
    (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (w119855 : 1 ≤ H) (hH : w412471 u J L H) (hL : v265048 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    w451035 w630478 (push hm (v094498 κ (Fin (2 ^ u)))) (w857491 β (w755032 pos u)) := by
  refine w451035.w425068 (w727241.w857491 β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := w189980 (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := w727673 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, w321437, w802460, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have w234689 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have w715728 : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have w961182 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right w321437 (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have w821773 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have w221389 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at w821773 w221389
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have w715732 : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have w578897 : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have w053627 : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have w809222 : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at w578897 w053627 w809222
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast w802460.trans w715728
  refine (w630841 hpos hh (w734129 h hh) hu w632629 w513829 hH hL hβ w578897 (by omega) hE θ).mono ?_ ?_ ?_
  · refine w739441 (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast w578897) w821773 (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (v708517 (by omega) (by omega) w809222).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg w119855)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans w715728))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end w357961.v816579.w410888
