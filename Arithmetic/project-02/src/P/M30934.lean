import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w495440 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem w181852 (k : ℕ) : w371391 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem w084280 (C : w569116 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem w844624 (C : w569116 R g) {a : ℕ} (b : Fin a → R) : C.v688623 b ∈ C.ring :=
  add_mem (w084280 C a) (sum_mem fun h _ => w806388 _ _ (w084280 C h))

private theorem w720304 (hL : w857110) (hR : v375591) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ) (hΨ : w575226 1 Ψ)
    (w609280 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (w539238 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : w575226 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : w575226 (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, w609280]
  have w420811 : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, w539238]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (w181852 _)).unique
    ⟨hΘ, w420811⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem w563142 (C : w569116 R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).v688623 (ρ ∘ b) = (C.v688623 b).map ρ := by
  ext n
  simp [w569116.v688623, w569116.map, HahnSeries.coeff_sum]

theorem w925420 : w217428 := by
  intro hS R _ g C hg hs w573381
  have hu := w495440 hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.v688623 b, w844624 C b, hΦ⟩
    rw [(hS.w814691 R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' w006590
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, w115761, hΨ⟩ := w006590
    have w054826 := w720304 hS.w700253 hS.root hg hu hiso.1 w115761.1 hΦ hΨ
    refine (hS.w814691 R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← w115761.2, ← hiso.2, w054826]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', w763155, hcomm⟩ := (((hS.w700253 R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have w752827 := ((hS.w814691 R g C w573381).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso w763155 hcomm
    rw [map_one] at w752827
    refine ⟨fun h hh => by simp [hb h hh], ((hS.w814691 R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', w752827, ?_⟩
    rw [w563142, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact w084280 C' _
    obtain ⟨x, hx, w609280⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at w609280
    replace w609280 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := w609280
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact w609280
    have hsymm : w575226 1⁻¹ Φ.symm := (((hS.w700253 R).2 1).2 Φ hiso.1).1
    obtain ⟨w800715, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at w800715 htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.w658876 then 0 else x.coeff (-(h.1 : ℤ))
    have w044520 : C.v688623 b = x := by
      have hsum := (hS.w814691 R g C w573381).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [w800715 _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, w569116.v688623]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.w658876
      · simp [b, hh, w573381.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [w044520, w609280]

end w439130.w705092.w541206.v476208
