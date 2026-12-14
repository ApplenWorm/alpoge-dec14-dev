module
public import P.M23403
public import P.M05877

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w003823

theorem w011049 (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem w529607 {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨w702711, hPx, w593010⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at w702711)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at w702711)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp w593010⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨w258666, h1⟩, ⟨w694981, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at w258666
    have hb : b ≠ 0 := by rintro rfl; simp at w694981
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt w258666]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt w694981]
      exact h2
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

theorem w980746 (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := w146379.w936819 f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem w004643 {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem w349300 {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem w717602 {z : ℕ} (hp : (z + 1).Prime) : w920495 (z + 1) = w920495 z * (z + 1) ^ 2 := by
  unfold w920495
  rw [w004643 hp, mul_pow]

theorem w519654 {z : ℕ} (hp : (z + 1).Prime) : (w920495 z).Coprime ((z + 1) ^ 2) := by
  unfold w920495
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem w563205 (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (v124596 f (z + 1)).card = (v124596 f z).card * w641900 f (z + 1) := by
  have hcop := w519654 hp
  set l := z + 1 with hl
  unfold v124596 w641900
  rw [w717602 hp, ← w529607 hcop
    (fun x => x.Coprime (w920495 z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, w246520⟩, hlast, w220781⟩
      exact ⟨⟨hQx, w220781⟩, w246520, hlast hp⟩
    · rintro ⟨⟨hQx, w220781⟩, w246520, hlast⟩
      exact ⟨⟨hQx, w246520⟩, fun _ => hlast, w220781⟩
  · intro x
    refine and_congr (w011049 x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun w722294 => ?_)
    refine not_congr (w980746 f ?_ x)
    unfold w920495
    refine pow_dvd_pow_of_dvd ((w722294.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (w980746 f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      w011049]

theorem w651904 (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    v124596 f (z + 1) = v124596 f z := by
  unfold v124596
  rw [w920495, w349300 hp, ← w920495]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end w003823

open w003823 in
theorem w577579 : w003823 := by
  intro f z
  induction z with
  | zero =>
    have hadm : v124596 f 0 = {0} := by
      ext x
      simp [v124596, w920495, primorial_zero, Nat.not_prime_zero]
    simp [w266493, hadm, w920495, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold w266493
      rw [w563205 f hp, w717602 hp, Nat.totient_mul (w519654 hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold w266493
      rw [w651904 f hp, w920495, w349300 hp, ← w920495]

end w439130.w859866
