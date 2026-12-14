import P.M39478
import P.M49154

namespace w595962

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def w685835 (α : G →* RingAut (w731685 j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (w731685 j).subtype

private theorem w083061 {α : G →* RingAut (w731685 j)} {a : Matrix κ κ ℤ} :
    a ∈ w685835 α ↔ ∃ h : a ∈ w731685 j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [w685835, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem w326537 [Fintype G] (α : G →* RingAut (w731685 j)) {d : ℕ} (dual : w071226 j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : w685835 α →+ ℤ) :
    ∃ b : w685835 α, ∀ a : w685835 α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : w731685 j) : ((∑ s, α s a : w731685 j) : Matrix κ κ ℤ) ∈ w685835 α :=
    w083061.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : w731685 j →+ w685835 α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := w083061.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : w731685 j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def w201555 (t : ℕ) : ℕ := w043057 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem w757602 : Computable w201555 :=
  w677829.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem w737708 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ w200342) (χ : G →* w200342) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → w071226 j t.factorial → w223412 j E t.factorial → w223412 j E' t.factorial →
    (∀ s, w403993 (ρ s) (χ s) E E) → (∀ s, w403993 (ρ s) (χ s) E' E') →
    (∀ s a, v551114 j j a → ∃ a', v551114 j j a' ∧ w290905 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ v551114 j j u ∧ (∀ s, w290905 (ρ s) (ρ s) u u) ∧
      (jᵀ * (w201555 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual w455305 w351071 conj conj' lin
  obtain ⟨α, hα⟩ := w407904 lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (w200342.v375454 (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : w200342) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, w403993 (ρ s) (χ s) F F) (s) (a b : w731685 j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := w200342.v439727 (by
    rw [w216437, w216437, transpose_map, hα, hα, w345394.1 (hF s),
      w345394.1 (conj s), ← w620895, ← w580740, ← transpose_map,
      ← w216437, ← w216437, e])
  let π : w200342 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    w455305.w375592 t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t := (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (w567507 : w223412 j F t.factorial) (hF : ∀ s, w403993 (ρ s) (χ s) F F) :
      ∀ a ∈ w685835 β, ∀ b, F * b = aᵀ * E → b ∈ w685835 β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := w083061.1 ha
    refine w083061.2 ⟨w567507.w181385 w455305 ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, w567507.w181385 w455305 ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := w567507.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := w567236 κ j (w685835 β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (w083061.1 ha).1)
    (w455305.v873494 d) (w351071.v873494 d) (closed w455305 conj) (closed w351071 conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (w326537 β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := w083061.1 hu
  refine ⟨u, unit, w396606.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [w290905]
  conv_rhs => rw [show u.map ((↑) : ℤ → w200342) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end w595962
