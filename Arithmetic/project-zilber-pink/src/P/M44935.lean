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
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      w199237 u J (L 0) ∧ v265048 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (w856709.v905047 ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, w513829, hR⟩ := hu
  have w149917 : (J : ℝ) ≤ 2 ^ u := w513829.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, w262360, hS⟩ := w380695 hu2 w149917 hR
  rcases Nat.eq_zero_or_pos J with rfl | w632629
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using w262360, fun _ => ⟨0, u.zero_le, w962155.v665726.v163401⟩⟩, hS⟩
  · exact ⟨L, J, w632629, w513829, ⟨_, w262360, fun j => ⟨(t j).p, (t j).hp,
      (v949032.smul _ _).trans (w508358 (t j)).v163401⟩⟩, hS⟩

private theorem w423016 {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (w651222 → Q) → ℚ) :
    w356815 ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using w356815.w077417 (c : ℤ) ((a : ℚ) • T)

theorem w361709 {u J : ℕ} (w513829 : 0 < J) (L : Fin 3 → (w651222 → Fin (2 ^ u)) → ℚ)
    (hL : w199237 u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (w651222 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        w983708 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          w476846 (H ^ k) (R P) (w372561 w575383 fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu w208019 using hp
  choose H a ha0 w934672 w366542 using fun j => (w208019 j).w097677
  choose b w055743 hb using fun c => w078311 (L c)
  obtain ⟨q, hqa, hqb, w190203⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => w055743 c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(v804236 L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast w190203) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then v940478 L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos w190203 k, by push_cast; gcongr; linarith, ?_⟩, ?_, w959417 w513829 hτ P⟩⟩⟩
  · rw [w626866 hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [w872696, smul_sum, smul_ite, smul_zero] using w143392 (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (w423016 (hqb c) (L c)).v950772 (hb c)) hpu
      (fun j => (w423016 (hqa j) (R₀ j)).trans (w366542 j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((w162357 τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem w353947 {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : w379801 g → (w651222 → Q) → ℚ) (sz : w379801 g → Fin 4 → ℕ) (w240261 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, w476846 H (R s) (w372561 w575383 fun i => Fin (sz s i))) (π : w552288 g → Λ)
    (hm : v879065 g → Λ) :
    w476846 (H ^ g ^ 2) (push hm (v923275 R))
      (w372561 (E := w379801 g × Fin 4 ⊕ v879065 g)
        (Sum.elim (fun w b => π (w544040 w.1 (w575383 w.2 b))) fun e b => cond b (hm e) (π (v614483 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q w190203 w006533 hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => w190203 s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => w006533 s).trans_eq (by simp)
  · have hz := w821274 w575383 (fun s => (q s : ℚ) • R s) sz w240261 hq π hm
    simp only [w427301] at hz
    exact hz

end w080086

end w357961
