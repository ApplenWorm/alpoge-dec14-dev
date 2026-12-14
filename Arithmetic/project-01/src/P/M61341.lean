import Mathlib
import P.M94773
import P.M61749
import P.M50828
import P.M19542
import P.M79144
import P.M70020
import P.M87296
import P.M06889
import P.M67527

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma w953547 (w643367 : w556393) (w327293 : w311857) {𝔩 : Lie g} {τ : w300491 g}
    (hN : w496948 𝔩 τ) {W : v460876 g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ w398963 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have w118788 : ∀ Z ∈ w398963 𝔩, (toR W * Z).trace = 0 := by
    intro Z w512847
    have hZ' : Z ∈ w600514 {A : v460876 g ℚ | ∀ B ∈ ({W} : Set (v460876 g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) w512847
    exact ((w643367 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (w327293 g 𝔩 τ hN).2.1 _ hR w118788
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma w899999 (X : v460876 g ℚ) : ∃ (B : v460876 g ℤ) (k : ℤ), k ≠ 0 ∧ v886128 B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (w613553 g × w613553 g)) (fun p => X p.1 p.2)
  choose z hz using fun p : w613553 g × w613553 g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [v886128, this, zsmul_eq_mul]

private def w540616 (N : ℕ) (v : w662671 g ℤ) : Set (v460876 g ℚ) :=
  {X | ∃ (B : v460876 g ℤ) (k : ℤ), k ≠ 0 ∧ v886128 B = (k : ℚ) • X ∧ (N : ℚ) • v886128 B = v886128 (v987712 v B)}

private lemma w538798 (w643367 : w556393) (w327293 : w311857) {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ)
    {N : ℕ} (w595136 : 0 < N) {v : w662671 g ℤ}
    (w573381 : ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0) (X : v460876 g ℚ) :
    X ∈ 𝔩 ↔ X ∈ w540616 N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := w899999 X
    refine ⟨B, k, hk, hB, ?_⟩
    have w536209 : v886128 B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • v886128 B - v886128 (v987712 v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ w536209) (w573381 B).1
    exact sub_eq_zero.mp (w953547 w643367 w327293 hN hW (w573381 B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (w573381 B).1
    have w713276 : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast w595136.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ w713276, one_smul] at h

private lemma w998951 (K : ℝ) : {v : w662671 g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (w613553 g × w613553 g) × (w613553 g × w613553 g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v w573381
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((w573381 p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((w573381 p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma w507800 (w643367 : w556393) (w327293 : w311857) (hS : w112019) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | v699124 (𝔩 : Set (v460876 g ℚ)) N ∧ ∃ τ, v354052 c τ ∧ w496948 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((w998951 (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, w496948 𝔩 τ ∧ ∀ A : v460876 g ℤ, v886128 (v987712 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • v886128 A - v886128 (v987712 v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨w595136, τ, hN, w573381⟩ w431854 ⟨-, τ', hN', hv'⟩
    ext X
    rw [w538798 w643367 w327293 hN w595136 w573381, w538798 w643367 w327293 hN' w595136 hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, w573381⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, w573381⟩

theorem w235659 : w298796 := by
  intro g c N hc
  exact w507800 w495906 w085930 (w780352 w550940 w495906 w085930 w449285 w650836 w314442 w081541) g c N hc

end w810138
