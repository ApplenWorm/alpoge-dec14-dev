module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w146379

theorem w936819 (f : ℤ[X]) (n x : ℕ) :
    (n : ℤ) ∣ f.eval (x : ℤ) ↔ (n : ℤ) ∣ f.eval ((x % n : ℕ) : ℤ) := by
  have hsub : (n : ℤ) ∣ f.eval (x : ℤ) - f.eval ((x % n : ℕ) : ℤ) := by
    refine dvd_trans ?_ (Polynomial.sub_dvd_eval_sub _ _ f)
    refine ⟨((x / n : ℕ) : ℤ), ?_⟩
    have h : ((x % n : ℕ) : ℤ) + (n : ℤ) * ((x / n : ℕ) : ℤ) = (x : ℤ) := by
      exact_mod_cast Nat.mod_add_div x n
    linarith
  constructor
  · intro hx
    simpa using dvd_sub hx hsub
  · intro hr
    simpa using dvd_add hsub hr

theorem w760777 {a b : ℕ} (h : a.Coprime b) (z : ℤ) :
    ((a * b : ℕ) : ℤ) ∣ z ↔ (a : ℤ) ∣ z ∧ (b : ℤ) ∣ z := by
  push_cast
  refine ⟨fun hz => ⟨dvd_trans (dvd_mul_right _ _) hz, dvd_trans (dvd_mul_left _ _) hz⟩, fun hz => ?_⟩
  exact (Nat.isCoprime_iff_coprime.mpr h).mul_dvd hz.1 hz.2

end w146379

open w146379 in
theorem w456428 : w146379 := by
  intro f a b h
  unfold w576438
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨w702711, hdvd⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at w702711)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at w702711)
    rw [w760777 h] at hdvd
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (w936819 f a x).mp hdvd.1⟩,
      ⟨Nat.mod_lt _ hb, (w936819 f b x).mp hdvd.2⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨w258666, h1⟩, ⟨w694981, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at w258666
    have hb : b ≠ 0 := by rintro rfl; simp at w694981
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, ?_⟩
    rw [w760777 h, w936819 f a, w936819 f b, hc.1, hc.2,
      Nat.mod_eq_of_lt w258666, Nat.mod_eq_of_lt w694981]
    exact ⟨h1, h2⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have w245098 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact w245098.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

end w439130.w859866
