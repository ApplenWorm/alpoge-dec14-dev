module
public import P.M55174

@[expose] public section

namespace w387988

open Polynomial w703637 Finset

open scoped Classical in
private lemma w038570 (f : ℤ[X]) {M N : ℕ} (hMN : 2 * M ≤ N) :
    w240557 f 2 M M ≤
      ((Finset.Icc 1 N).filter fun n : ℕ => w074685 2 (f.eval (n : ℤ))).card := by
  unfold w240557
  refine card_le_card_of_injOn Int.toNat ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter, mem_Ioc] at hm
    rw [mem_coe, mem_filter, mem_Icc]
    have h0 : 0 ≤ m := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact hm.2
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Ioc] at ha hb
    omega

private lemma w444299 {t c M N x : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hc : 1 / (2 * t) ≤ c) (hN : N ≤ 4 * M) (hx : c * M - M / (4 * t + 1) ≤ x) :
    N / (16 * t) ≤ x := by
  have h1 : M / (4 * t + 1) ≤ M / (4 * t) :=
    div_le_div_of_nonneg_left hM (by positivity) (by linarith)
  have h2 : 1 / (2 * t) * M ≤ c * M := mul_le_mul_of_nonneg_right hc hM
  have h3 : 1 / (2 * t) * M - M / (4 * t) = M / (4 * t) := by
    field_simp
    ring
  have h4 : N / (16 * t) ≤ M / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open scoped Classical in
theorem w794574 : w329246 := by
  intro K hI hD f hf H hH hfix N hN
  unfold w545475 at hN
  have hG : w537312 K f.natDegree H 2 0
      (4 * 4 ^ (2 * w493095 f.natDegree H)) ≤ N / 2 := by
    have : w146181 K f.natDegree H 2 = w537312 K f.natDegree H 2 0
        (4 * 4 ^ (2 * w493095 f.natDegree H)) := rfl
    omega
  have w725415 := hI f hf H hH 2 le_rfl 0 _ (N / 2) (N / 2) hG (by simp) le_rfl
  have hc := hD f hf H hH 2 le_rfl hfix
  have hle := w038570 f (M := N / 2) (N := N) (by omega)
  have h4 : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  unfold w057405 at hc
  unfold w240594
  generalize N / 2 = M at w725415 hle h4
  generalize w493095 f.natDegree H = B at w725415 hc ⊢
  have hle' : (w240557 f 2 M M : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n : ℕ => w074685 2 (f.eval (n : ℤ))).card : ℝ) := by
    exact_mod_cast hle
  push_cast at w725415 ⊢
  have hx := (abs_le.mp w725415).1
  refine le_trans (w444299 (t := (4 : ℝ) ^ (2 * B)) (M := (M : ℝ))
    (by positivity) (by positivity) hc h4 ?_) hle'
  linarith

end w387988
