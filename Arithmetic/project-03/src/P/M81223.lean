module
public import P.M83127
public import P.M35521

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem w966935.smul {x z h : K} {n : ℕ} (hh : R.w966935 F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.w966935 F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [w523590 k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem w317893 (hx : Transcendental F x) : w093574 F x x = 1 :=
  (algebraMap K L).injective (by
    rw [w567621 k L hx, w853243 (w798476 k L hx), map_one])

theorem w996180 (hx : Transcendental F x) {h : K} :
    R.w966935 F x x n h ↔ h ∈ v124024 F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / w093574 F x x ^ n = h := by rw [w317893 k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem w808210.w996180 (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = v124024 F k L x n)
    (ho : R.w808210 fun a => algebraMap K L (e a)) {h : K} :
    R.w966935 F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / w093574 F x x ^ n = g := fun g =>
    by rw [w317893 k L hx, one_pow, div_one]
  have w681963 : ∀ a, e a ∈ v124024 F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.w808210 fun a => algebraMap K L (e a / w093574 F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (w808210.w379442 w681963 ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (w808210.w379442 w681963 ho' c).2 hc

variable [IsAlgClosed w091031] [w523590 w091031 w084172]

theorem w012146.w947599 (hx : Transcendental F x)
    (hz : R.v967289 (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.w012146 (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.v967289 (algebraMap K L u)) (hy : R.v055553 (algebraMap K L y) = 1)
    (hh : h ∈ v124024 F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * w093574 F x u ^ n = h * y) :
    R.w966935 F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [w152486 hx hz hu]
  have hd : w093574 F x u ^ n ≠ 0 := pow_ne_zero _ (hu.w525488 hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / w093574 F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have w573381 : algebraMap K L (h / w093574 F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, w800039, w800039, map_div₀, hy, div_one]
  rw [← hf.w831128 hA, ← w573381]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem w966935.w390964 {sp : v921748 k L → v921748 w091031 w084172} (w217862 : R.w300617 sp)
    (hg : R.v407544) (hx : Transcendental F x) (hz : R.v967289 (algebraMap K L z)) {h : K}
    (hh : R.w966935 F x z n h) :
    algebraMap K L (h / w093574 F x z ^ n) ∈ w943667 k (algebraMap K L z) n ∧
      R.v711957 (algebraMap K L (h / w093574 F x z ^ n)) ∈ w943667 w091031 (R.v711957 (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / w093574 F x z ^ n) ∈ w943667 k (algebraMap K L z) n :=
    (w954605 hx (hz.w938654 F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [w217862.w805037 hg hz n]
  exact w217862 _ _ h1

end v760493

end w439130.w250134
