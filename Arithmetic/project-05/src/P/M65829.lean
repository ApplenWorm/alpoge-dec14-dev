module

public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real

private theorem w019920 (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

private theorem w668909 {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem w287490 : w286532 := by
  classical
  intro C w160648 w824851 w028192 r A a b z hz X hX f u v D t₀ H hf w795580 w639332 w358853 ht₀ w175679 hH
  have hT := hX
  simp only [w675055] at hT
  push_cast at hT
  set j₀ : ℕ := w841892 r A a with w644680
  set J : ℕ := w265559 r A a b with w094489
  set η : ℝ := 1 / ((a : ℝ) + 1) with w978582
  set B : ℝ := (b : ℝ) + 1 with w332491
  have hB : 0 < B := by positivity
  have w281186 : (0 : ℝ) < J := by
    have : 0 < J := by rw [w094489, w265559]; omega
    exact_mod_cast this
  have w712524 : (0 : ℝ) ≤ (w355191 C r a J : ℝ) := Nat.cast_nonneg _
  have w670771 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have w378614 : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have w176754 : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg w670771 _
  have w620232 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg w378614 _
  have w718680 : (w355191 C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have w172781 : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have w167091 : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have w966046 : 0 < X := by linarith
  have w615430 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have w663348 : (z : ℝ) ≤ X ^ (η / 2) :=
    w668909 w670771 (2 * (a + 1)) (by omega)
      (by rw [w978582, div_div]; push_cast; congr 1; ring) w172781
  have w606438 : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    w668909 w378614 (a + 1) (by omega) (by rw [w978582]; push_cast; ring) w167091
  have w484762 : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((w870271 r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [w870271] at this
    push_cast at this
    linarith
  have w922698 : 1 ≤ z := by
    have : 0 < w870271 r b := by rw [w870271]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos w922698
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((w265559 r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [w265559, w332491]; push_cast; ring
    rw [w094489, this]
    linarith
  have w982313 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add w966046]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle w663348 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with w677583
  have h1 := w160648 f u v D w358853 t₀ H z w922698
  have w155328 : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply w019920 f hf r J w795580
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have w888618 : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have w168975 : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at w888618 w168975
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have w725415 := w028192 r A a J X w718680 f u v D m hf w795580 w639332 w358853 habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans w725415)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨w028466, hiS⟩ := hi
      rw [w677583, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, w105227, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using w028466, p, hp, w982313 p hHp, w105227, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have w465220 := w824851 S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    w465220.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ w155328) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have w886785 : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 w615430, mul_le_mul_of_nonneg_left (w606438.trans hH)
        w281186.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk w281186
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with w357003
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have w917482 : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast w795580
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left w484762 (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨w438260, p, hp, w042980, w105227, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [w357003, mem_filter]
      exact ⟨w438260, p, hp, w042980, hpz, fun h => w105227 (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [w677583, mem_filter]
      exact ⟨w438260, p, hp, w042980, not_le.1 hpz, w105227, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end w387988.w703637
