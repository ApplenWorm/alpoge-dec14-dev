import Mathlib
import P.M72305
import P.M52144
import P.M70814
import P.M36872
import P.M34468

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w689455

open Polynomial WeierstrassCurve.Affine w733392.w556726.U

noncomputable section

def w717821 (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem w849066 (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with w677583
  have w903681 : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, w573381, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp w573381
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set w386976 := w717821 L N hN
  have w147088 : L.lattice ≤ S := le_sup_left
  have w777698 : S ≤ w386976.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [w386976, w717821]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [w386976, w717821]
      field_simp
      linear_combination h
  let w128421 := Submodule.basisOfPidOfLE w777698 w386976.latticeBasis
  have w296595 : Module.finrank ℤ S = w128421.1 := by
    rw [Module.finrank_eq_card_basis w128421.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis w128421.2
  have w400025 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono w777698
    rwa [PeriodPair.finrank_lattice] at this
  have w615558 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono w147088
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : w128421.1 = 2 := by omega
  let w583709 : Module.Basis (Fin 2) ℤ S := w128421.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((w583709.repr s 0 : ℤ) : ℂ) * (w583709 0 : ℂ) + ((w583709.repr s 1 : ℤ) : ℂ) * (w583709 1 : ℂ) := by
    intro s
    have e := w583709.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have w477261 : ⊤ ≤ Submodule.span ℝ (Set.range ![(w583709 0 : ℂ), (w583709 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(w583709 0 : ℂ), (w583709 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (w147088 L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (w147088 L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(w583709 0 : ℂ), (w583709 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank w477261 (by simp)
  refine ⟨⟨(w583709 0 : ℂ), (w583709 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← w903681]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (w583709 0).2) (S.smul_mem n (w583709 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨w583709.repr ⟨z, hz⟩ 0, w583709.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem w516596 (l : ℂ) (w308160 : l ≠ 0) (w239942 : l ≠ 1) (T : (w651222 l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : v885827 l, Λ.N = N ∧ Λ.w249014 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, w755446, w412689⟩ := w733392.w556726.w708189 l w308160 w239942
  obtain ⟨w081924, w441061, hsurj⟩ := w733392.w556726.w772494.w317708 l L1 w412689
  obtain ⟨z0, w333658⟩ := hsurj T
  have w225125 : ∀ k : ℤ, w582343 L1 (v150566 l) (w651222 l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (w733392.w556726.w772494.w447192 l L1 w081924) k z0
    rw [zsmul_eq_mul] at this
    rw [← w333658]
    exact this
  have w767019 : ∀ k : ℕ, w582343 L1 (v150566 l) (w651222 l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := w225125 k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have w990699 : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← w441061, w767019, ← hT, addOrderOf_nsmul_eq_zero]
  have w472461 : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk w881811
    rw [← w441061, w767019] at w881811
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero w881811)
  obtain ⟨L', hL'⟩ := w849066 L1 z0 N (by omega) w990699
  obtain ⟨L2, w932270, w392613⟩ := w733392.w556726.w269453 L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [w932270]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have w102701 : w711415 L1 L2 (v150566 l) (w651222 l) = AddSubgroup.zmultiples T := by
    rw [w733392.w556726.w772494.w033297 l L1 L2 w081924]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = w582343 L1 (v150566 l) (w651222 l) z
      rw [e1, w081924, (w441061 _).2 hk, zero_add, w225125]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, w225125 k⟩
  obtain ⟨_, _, w226912, w540315, w464703⟩ := w733392.w556726.w706545
  have w557112 : M.det.natAbs = N := by
    rw [← w540315 l L1 L2 M w412689 h0 h1, w102701, v121985, Nat.card_zmultiples, hT]
  have hprim := w464703 L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk w881811 => w557112 ▸ w472461 k hk w881811⟩
  refine ⟨⟨L1, L2, M, w755446, w392613, h0, h1, hprim, w412689⟩, w557112, ?_⟩
  show w069397 (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (v150566 l) = _
  rw [if_neg (by decide), w226912 l L1 L2 w412689 hle, w102701]

end

end w733392.w556726.w689455
