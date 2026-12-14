import P.M30886
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 w439130.V

namespace w723621
open v748001

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem w796526 (hL : w800262) {c c' : ℝ} {a : WittVector p S} (h : w130144 p K n x c a)
    (hc : c ≤ c') : w130144 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem w138514 (hL : w800262) {c c' : ℕ} {a : WittVector p S} (h : w130144 p K n x c a)
    (hc : c ≤ c') : w130144 p K n x c' a :=
  w796526 hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem w390933 (c : ℝ) : w130144 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem w975627 (hL : w800262) (c : ℕ) (m : ℤ) : w130144 p K n x c (m : WittVector p S) :=
  w796526 hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem w169499 (hL : w800262) {c : ℕ} {a b : WittVector p S} (ha : w130144 p K n x c a)
    (hb : w130144 p K n x c b) : w130144 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem w137287 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a) :
    w130144 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem w385127 (hL : w800262) {c c' : ℕ} {a b : WittVector p S} (ha : w130144 p K n x c a)
    (hb : w130144 p K n x c' b) : w130144 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem w475776 (hL : w800262) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, w130144 p K n x c (f i)) : w130144 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w130144 p K n x c) (fun _ _ => w169499 hL) (w390933 _) h

private theorem w718207 (hL : w800262) {c : ℕ} {a : WittVector p S} (ha : w130144 p K n x c a) (m : ℕ) :
    w130144 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using w975627 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w385127 hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem w149545 (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem w407736 [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0) (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end w723621

open w723621 in
theorem w095883 (hL : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ} {u a : WittVector p S}
    (hu : v748001.w130144 p K n x c u) (ha : a.coeff 0 ∈ v748001.w714333 p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : v748001.w130144 p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have w579870 : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua, WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := w407736 w579870 (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left, w149545 _ _ hj]
  have w925897 : v748001.w130144 p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | w802658
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ w802658]; exact Submodule.zero_mem _
  have hds : v748001.w130144 p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := w975627 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact w169499 hL h1 (w137287 hL (w385127 hL hu w925897))
  have hsum : v748001.w130144 p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    w475776 hL _ _ fun i hi => w138514 hL (w718207 hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact w138514 hL (w385127 hL w925897 hsum) hle j hj

end w439130.w078010
