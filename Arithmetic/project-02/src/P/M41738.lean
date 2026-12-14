import P.M42928

open scoped BigOperators
namespace w439130.Flat.v033979
open MvPolynomial w698235

theorem w627341 : w698235 := by
  intro r T k f hT hk
  obtain ⟨M, w262441⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := w262441 ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have w361782 : w807820 r = 8 * M := by rw [← w262441]; rfl
  have hN : 50 * (T * w807820 r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [w361782] at hk
  have w754520 : 400 * (T * M) ≤ k := by linarith
  have w171548 : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have w433931 : 400 * M ≤ k := by linarith
  have wall : ∀ (g : v943885 r) (i : Fin 5), 0 < g.v668546 i ∧ g.v668546 i ≤ 41 * M := fun g i => by
    rw [← w262441]; exact w492913 g i
  have w712315 : ∀ s, f.w393435 s ≤ 41 * M := fun s => by rw [← w262441]; exact w488636 f s
  have w717726 : f.e ≤ M := by rw [← w262441]; exact (w523865 f).2
  have w132921 : f.k ≤ M := by rw [← w262441]; exact w063956 f
  have w187560 := wall f 2
  obtain ⟨u1, w780697, w991243⟩ := w350289 f
  obtain ⟨s1, s2, w624511⟩ := w849338 f
  obtain ⟨t1, t2, w823203⟩ := w203481 f
  obtain ⟨w223984, y2, w501625⟩ := w581105 f 0
  obtain ⟨w926895, E2, w209888⟩ := w581105 f 1
  obtain ⟨n1, w570428, w074350⟩ := w581105 f 2
  have w849239 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have w058584 : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul w754520 w754520
  have w783266 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) w171548
  refine ⟨?_, ?_, ?_, fun s => ⟨(w840988 f s).1, (w840988 f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.v668546 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold v943885.v748800
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (w817740 (w576732 n1 t1) f.e).trans (by omega)
      · exact (w576732 (w817740 w223984 f.k)
          (w817740 (w576732 w926895 (w576732 u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (w507271 _ a).trans ?_
      unfold v943885.v748800
      refine (w923966 _ _).trans ?_
      have h1 := w322194 (w079280 w570428 t2) f.e
      have h2 := w079280 (w322194 y2 f.k)
        (w322194 (w079280 E2 (w079280 w780697 s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := w607322 (n := f.e) (k := k) (by omega)
      linarith
    · unfold v943885.v748800
      have hL := (w074350.mul w823203).pow f.e
      have hR := (w501625.pow f.k).mul ((w209888.mul (w991243.mul w624511)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [w371038] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.v668546 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul w717726 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul w433931 w433931
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.v791575 ^ 2 * f.w185648 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (w817702 f).pow T
    rw [hlead] at hw ⊢
    have hd := w576732 (w576732 (w817740 u1 2)
      (w817740 n1 f.e)) (w817740 t1 (f.e - 1))
    have hc := w079280 (w079280 (w322194 w780697 2) (w322194 w570428 f.e))
      (w322194 t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.w393435 2 ≤ 8 := w849239
    have w815067 : f.w014387 ≤ 63 * (M * M) := by
      have h1 : f.e * f.v668546 2 ≤ M * (41 * M) := Nat.mul_le_mul w717726 w187560.2
      have h2 : (f.e - 1) * f.w393435 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have w799057 : f.w014387 = (if f.shift then 14 else 0) + f.e * f.v668546 2 + (f.e - 1) * f.w393435 2 := rfl
      rw [w799057]
      linarith
    refine ⟨(w817740 hd T).trans ?_, fun a => (w507271 _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (w322194 hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T w717726
      exact w643438 (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T w815067
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * w807820 r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * w807820 r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * w807820 r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * w807820 r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (w507271 _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.v489398 s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => w817740 (w840988 f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (w259063 _ _).trans ?_
      calc ∏ s, w681076 (f.v489398 s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => w270201 _) fun s _ => w322194 (w840988 f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := w643438 (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.v489398 s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.w393435 s) fun s _ => (w840988 f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.w393435 s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (w712315 s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN w433931
            have h0 : 0 ≤ T * w807820 r * M := Nat.zero_le _
            rw [sq]
            linarith

end w439130.Flat.v033979
