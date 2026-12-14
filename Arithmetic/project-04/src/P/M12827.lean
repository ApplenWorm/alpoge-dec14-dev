module
public import P.M98314
public import P.M09011
public import P.M78006

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem w087241 (f : Frame W p L) (w822623 : IntermediateField.adjoin ℚ {w420111 W} = ⊤)
    (a b : F →+* L) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ (w177084 (f.τ b)).lattice ↔ ∃ ω ∈ (w177084 (f.τ a)).lattice, z = c * ω) :
    a = b := by
  have hbasis : (w508455 (f.τ a) c hc).lattice = (w508455 (f.τ b) 1 one_ne_zero).lattice := by
    ext z
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    have hb : (∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * (f.τ b : ℂ)) = z) ↔
        ∃ ω ∈ (w177084 (f.τ a)).lattice, z = c * ω := by
      simp only [one_mul]
      exact PeriodPair.mem_lattice.symm.trans (h z)
    have ha : (∃ m n : ℤ, (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = z) ↔
        ∃ ω ∈ (w177084 (f.τ a)).lattice, z = c * ω := by
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m * 1 + n * (f.τ a : ℂ), PeriodPair.mem_lattice.2 ⟨m, n, rfl⟩, by ring⟩
      · rintro ⟨ω, hω, rfl⟩
        obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hω
        refine ⟨m, n, ?_⟩
        rw [← hmn]
        change (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = c * (m * 1 + n * (f.τ a : ℂ))
        ring
    exact ha.trans hb.symm
  obtain ⟨g, hg⟩ := w783374 hc hbasis
  have w513829 : w949631 (f.τ a) = w949631 (f.τ b) := (w202222.2 _ _).2 ⟨g, hg⟩
  have hj : a (w420111 W) = b (w420111 W) := by
    apply f.ι.injective
    rw [w420111, f.invariant, f.invariant, w513829]
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {w420111 W} := w822623 ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hj
  | algebraMap r => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

end w387988.v622112
