module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial

namespace w439130.w250134

theorem w596607 {O k : Type} [CommRing O] [Field k] (φ : O →+* k)
    (hφ : ∀ a, φ a ≠ 0 → IsUnit a) {m n : O[X]} (hm : m.Monic) (h : IsCoprime (m.map φ) (n.map φ)) :
    IsCoprime m n := by
  rw [← isUnit_resultant_iff_isCoprime hm]
  refine hφ _ ?_
  rw [← resultant_map_map]
  have w062960 : (m.map φ).Monic := hm.map φ
  have w795580 : (m.map φ).natDegree = m.natDegree := hm.natDegree_map φ
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := φ) (p := n))
  rw [hj, resultant_add_right_deg (m.map φ) (n.map φ) m.natDegree _ j le_rfl, ← w795580,
    w062960.coeff_natDegree, one_pow, one_mul]
  exact ((isUnit_resultant_iff_isCoprime w062960).2 h).ne_zero

theorem w622166 {O k : Type} [CommRing O] [Field k] (f : O →+* k) {m n : O[X]} (hm : m.Monic)
    (h : IsCoprime m n) {a : k[X]} (ha : a.degree < (m.map f).degree) (hd : m.map f ∣ 1 - a * n.map f) (i : ℕ) :
    a.coeff i ∈ f.range := by
  have : Nontrivial O := f.domain_nontrivial
  obtain ⟨u, v, huv⟩ := id h
  have w367314 : m ∣ 1 - (v %ₘ m) * n := by
    refine ⟨u + (v /ₘ m) * n, ?_⟩
    have w573381 := modByMonic_add_div v m
    linear_combination -huv - n * w573381
  have hc : IsCoprime (m.map f) (n.map f) := by simpa using h.map (mapRingHom f)
  have h1 : m.map f ∣ 1 - (v %ₘ m).map f * n.map f := by
    simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd f w367314
  have w469865 : m.map f ∣ ((v %ₘ m).map f - a) * n.map f := by
    convert dvd_sub hd h1 using 1
    ring
  have hlt : ((v %ₘ m).map f - a).degree < (m.map f).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ha)
    rw [hm.degree_map f]
    exact degree_map_le.trans_lt (degree_modByMonic_lt _ hm)
  have ha' : a = (v %ₘ m).map f :=
    (sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt (hc.dvd_of_dvd_mul_right w469865) hlt)).symm
  rw [ha', coeff_map]
  exact ⟨_, rfl⟩

end w439130.w250134
