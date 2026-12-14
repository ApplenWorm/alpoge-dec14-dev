module
public import P.M78551
public import P.M72242
public import P.M29212
public import P.M47446

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem w641217 (L : PeriodPair) (z₁ z₂ : ℂ) (h₁ : z₁ ∉ L.lattice)
    (h₂ : z₂ ∉ L.lattice) (h : L.weierstrassP z₁ = L.weierstrassP z₂) :
    z₁ - z₂ ∈ L.lattice ∨ z₁ + z₂ ∈ L.lattice :=
  (w532041 L).2 z₁ h₁ z₂ h₂ h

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

private lemma w101958 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    w030968 p v τ = ((((v 0).val : ℤ) : ℂ) * (w177084 τ).ω₁ +
      ((-((v 1).val : ℤ) : ℤ) : ℂ) * (w177084 τ).ω₂) / p := by
  simp only [w030968, w177084]
  push_cast
  ring

private lemma w988953 {p : ℕ} [NeZero p] (x : ZMod p) : (((x.val : ℤ)) : ZMod p) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma w222729 {p : ℕ} {v : Fin 2 → ZMod p} (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    v = 0 := by
  ext i
  fin_cases i <;> simp [h₀, h₁]

theorem w475658 (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hab' : a ≠ -b) (τ : ℍ) : w102959 p a τ ≠ w102959 p b τ := by
  have : NeZero p := ⟨(w571196 p).ne_zero⟩
  set L := w177084 τ
  have hnot : ∀ v : Fin 2 → ZMod p, v ≠ 0 → w030968 p v τ ∉ L.lattice := by
    intro v w573381 hmem
    rw [w101958, w655460] at hmem
    simp only [Int.cast_neg, w988953, neg_eq_zero] at hmem
    exact w573381 (w222729 hmem.1 hmem.2)
  intro h
  rcases w641217 L _ _ (hnot a ha) (hnot b hb) h with hm | hm
  · have e : w030968 p a τ - w030968 p b τ =
        (((((a 0).val : ℤ) - (b 0).val : ℤ) : ℂ) * L.ω₁ +
          (((b 1).val - ((a 1).val : ℤ) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [w101958, w101958]; push_cast; ring
    rw [e, w655460] at hm
    simp only [Int.cast_sub, w988953, sub_eq_zero] at hm
    exact hab (funext fun i ↦ by fin_cases i; exacts [hm.1, hm.2.symm])
  · have e : w030968 p a τ + w030968 p b τ =
        (((((a 0).val : ℤ) + (b 0).val : ℤ) : ℂ) * L.ω₁ +
          ((-(((a 1).val : ℤ) + (b 1).val) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [w101958, w101958]; push_cast; ring
    rw [e, w655460] at hm
    simp only [Int.cast_add, Int.cast_neg, w988953, neg_eq_zero] at hm
    exact hab' (funext fun i ↦ by
      fin_cases i
      exacts [eq_neg_of_add_eq_zero_left hm.1, eq_neg_of_add_eq_zero_left hm.2])

end w387988.v752461
