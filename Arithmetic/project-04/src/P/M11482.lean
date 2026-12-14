module
public import P.M98314
import P.M64649
import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w655460 (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma w153157 (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : w030968 p v τ - ((m : ℂ) - n * τ) / p ∈ (w177084 τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : w030968 p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (w177084 τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (w177084 τ).ω₂) / p := by
    simp only [w030968, w177084]
    push_cast
    ring
  rw [e, w655460]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem w446935 {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : w266749 W' Λ) (hc : c ≠ 0)
    (w481434 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (w177084 τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, w831277 W' p e ∧
      ∀ v, e v = w778996 W' Λ (c * w030968 p v τ) := by
  have hF := w532041
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have w357838 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (w177084 τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', w399353, e⟩ := (w481434 _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (w481434 _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → w778996 W' Λ a = w778996 W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, w078145 hF hΛ,
      (w827381 hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ w778996 W' Λ (c * w030968 p v τ)) fun v w ↦ by
      rw [← w078145 hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : w030968 p v τ + w030968 p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [w030968]
        push_cast
        ring
      rw [hsum, w153157]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v w573381 ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((w827381 hF hΛ _).mp w573381)
    have h0 := (w153157 p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := w803032 hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← w827381 hF hΛ, ← nsmul_eq_mul]
      change w691310 hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, w465981⟩ := (w481434 _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff w357838, mul_comm z, w465981, ← hmn]
      simp only [w177084]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, w153157]
    simp

end w387988.v622112
