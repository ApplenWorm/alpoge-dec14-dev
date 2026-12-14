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
      w983708 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ w476846 (H ^ k) (R P) (w372561 w575383 fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem w300903 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (w734129 : w704956 pos hm h)
    (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : w412471 u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → w624524 (κ * h) k}
    (hτ : τ ∈ w403448 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (w379801 (κ * h) → Fin (u * k + 1)) → (v879065 (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, v108763 L (τ 0) = ∑ P, R P ∧
      ∀ P, w476846 ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ w387122) (R P)) (w857491 n (w857491 β (w755032 pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : w379801 (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => v923275 fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [v108763, hsum, w542284]
  · refine w476846.w125422 (w515792 hpos w734129 _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (w019502 _ n β).1
    have w075934 := w289836 hu w632629 w513829 hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := v319376 (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using w075934)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have w745764 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := w807493 _ x
      _ ≤ ∏ _s : w379801 (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem w630841 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (w734129 : w704956 pos hm h)
    (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : w412471 u J L H) {e b : ℝ}
    (hL : v265048 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    w118812 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (w857491 n (push hm (v094498 κ (Fin (2 ^ u))))) (w857491 n (w857491 β (w755032 pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, w512847⟩ := v891008 L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := w421486 (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : w403448 (κ * h) k 1 A A => w300903 hpos hh w734129 hu w632629 w513829 hH hβ hk hE τ.2
  let x : (Λ → Fin n → v879065 κ → Fin (2 ^ u)) → v879065 (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (w387122 e)) i (w387122 e)
  refine ⟨w403448 (κ * h) k 1 A A × (w379801 (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (w403448 (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine w356815.w214213 ?_ (hR t.1 t.2).1
    exact w356815.sub' (fun _ w e => r e (fun i => w i (w387122 e)) 0) fun _ => rfl
  · have h1 : w857491 n (push hm (v094498 κ (Fin (2 ^ u)))) z = w857491 1 (v094498 (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ w403448 (κ * h) k 1 A A,
        (w127807 (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => v108763 L (τ i)) (x z) : ℝ) =
        ∑ t : w403448 (κ * h) k 1 A A × (w379801 (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [w127807, hsum τ]
    have h3 := w512847 (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem w549885 [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (w734129 : ∀ h, 0 < h → w704956 pos hm h) (hu : 300 ≤ u) (w632629 : 0 < J) (w513829 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (w119855 : 1 ≤ H) (hH : w412471 u J L H) (hL : v265048 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    w451035 w630478 (push hm (v094498 κ (Fin (2 ^ u)))) (w857491 β (w755032 pos u)) := by
  refine w451035.w425068 (w727241.w857491 β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg w119855
  obtain ⟨n₁, hn₁⟩ := w189980 (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := w727673 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, w321437, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have w234689 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans w234689)).trans hn
  have w177481 : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, w436837, w162422⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have w427098 : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, w999132⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have w053627 : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have w190087 : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have w629548 : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (w630841 hpos hh (w734129 h hh) hu w632629 w513829 hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine w739441 (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (v708517 (by omega) (by omega) w053627).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le w119855), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end w357961.v816579.w410888
