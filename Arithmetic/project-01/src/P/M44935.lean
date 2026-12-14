module

public import P.M32970
public import P.M22577
public import P.M04763
public import P.M72789
import P.M17755
import P.M99455
import P.M13801

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w080086

def w199237 (u J : ℕ) (D : (w651222 → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (w651222 → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    v949032 (R j) (w372561 w575383 fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem w926859 (h : ¬ w026558) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      w199237 u J (L 0) ∧ v265048 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have w000881 : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ w746401 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (w856709.v905047 ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J w513829 hI => ?_⟩)
    exact hu ⟨J, w513829, hI⟩
  filter_upwards [w000881, eventually_ge_atTop 2]
  rintro u ⟨J, w513829, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact w513829.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := w380695 hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | w632629
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, w962155.v665726.v163401⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, w632629, w513829, ⟨_, hL, fun j => ⟨_, (t j).hp, (v949032.smul _ _).trans (w508358 (t j)).v163401⟩⟩, hsplit⟩

private theorem w423016 {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (w651222 → Q) → ℚ) :
    w356815 ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using w356815.w077417 c ((a : ℚ) • T)

theorem w361709 {u J : ℕ} (w513829 : 0 < J) (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ) (hL : w199237 u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (w651222 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        w983708 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ w476846 (H ^ k) (R P) (w372561 w575383 fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).w097677.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => w078311 (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have w190203 : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have w094685 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 w190203
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (w423016 ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).v950772 (hint c)
  have hR' : ∀ j, w962155 w575383 (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (w423016 ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(v804236 L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then v940478 L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos w190203 k, ?_, ?_⟩, ?_, w959417 w513829 hτ P⟩⟩⟩
  · rw [w626866 hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [w872696, smul_sum] using w143392 (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((w162357 τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem w353947 {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : w379801 g → (w651222 → Q) → ℚ) (sz : w379801 g → Fin 4 → ℕ) (w240261 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, w476846 H (R s) (w372561 w575383 fun i => Fin (sz s i))) (π : w552288 g → Λ) (hm : v879065 g → Λ) :
    w476846 (H ^ g ^ 2) (push hm (v923275 R))
      (w372561 (E := w379801 g × Fin 4 ⊕ v879065 g)
        (Sum.elim (fun w b => π (w544040 w.1 (w575383 w.2 b))) fun e b => cond b (hm e) (π (v614483 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq w006533 hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => w006533 s).trans_eq (by simp)
  · have := w821274 w575383 _ sz w240261 hR π hm
    rw [w427301] at this
    rw [Nat.cast_prod]
    exact this

end w080086

end w357961
