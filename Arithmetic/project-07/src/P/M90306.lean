module
public import P.M25666
public import P.M49610

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def w433051 (L : PeriodPair) : PeriodPair where
  ω₁ := -L.ω₁
  ω₂ := L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have := LinearIndependent.pair_iff.1 L.indep (-s) t (by
      simp only [Complex.real_smul] at h ⊢
      push_cast
      linear_combination h)
    exact ⟨neg_eq_zero.mp this.1, this.2⟩

private lemma w340155 (L : PeriodPair) : (w433051 L).lattice = L.lattice := by
  ext z
  simp only [PeriodPair.mem_lattice, w433051]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

private lemma w150868 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (h : w266749 W L) : w266749 W (w433051 L) := by
  have hG : ∀ n, (w433051 L).G n = L.G n := fun n => by
    unfold PeriodPair.G
    rw [w340155]
  obtain ⟨h₂, h₃⟩ := h
  exact ⟨by rw [PeriodPair.g₂, hG, ← PeriodPair.g₂, h₂],
    by rw [PeriodPair.g₃, hG, ← PeriodPair.g₃, h₃]⟩

private lemma w700491 (L : PeriodPair) : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hω₂ : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
  have w795422 : (((L.ω₁ / L.ω₂).re : ℝ) : ℂ) = L.ω₁ / L.ω₂ :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h])
  have := LinearIndependent.pair_iff.1 L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, w795422, neg_mul, div_mul_cancel₀ _ hω₂,
      add_neg_cancel])
  exact one_ne_zero this.1

private lemma w521770 (hU : w778656) {W : WeierstrassCurve ℂ}
    (hW : W.Δ ≠ 0) : ∃ Λ : PeriodPair, w266749 W Λ ∧ 0 < (Λ.ω₁ / Λ.ω₂).im := by
  obtain ⟨L, hL⟩ := hU W hW
  rcases (w700491 L).lt_or_gt with h | h
  · refine ⟨w433051 L, w150868 hL, ?_⟩
    change 0 < (-L.ω₁ / L.ω₂).im
    rw [neg_div, Complex.neg_im]
    exact neg_pos.mpr h
  · exact ⟨L, hL, h⟩

private lemma w144425 (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep ((p : ℝ) * k + n) ((p : ℝ) * l - m)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    refine ⟨⟨l, ?_⟩, ⟨-k, ?_⟩⟩
    · exact_mod_cast (sub_eq_zero.mp h₂).symm
    · have : (n : ℝ) = p * -k := by linarith
      exact_mod_cast this
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    refine PeriodPair.mem_lattice.mpr ⟨-l, k, ?_⟩
    rw [eq_div_iff hp']
    push_cast
    ring

private lemma w962740 (Λ : PeriodPair) {p : ℕ} [Fact p.Prime]
    (v : Fin 2 → ZMod p) (m n : ℤ) :
    w807012 p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔
      v 0 = m ∧ v 1 = n := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have e : w807012 p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * Λ.ω₂ - ((((v 1).val : ℤ) - n : ℤ) : ℂ) * Λ.ω₁) / p := by
    simp only [w807012]
    push_cast
    ring
  rw [e, w144425 Λ hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

theorem w963544 (hU : w778656) (w467323 : w113605) (W : WeierstrassCurve ℂ)
    (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ (Λ : PeriodPair) (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), w266749 W Λ ∧
      0 < (Λ.ω₁ / Λ.ω₂).im ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ v, v ≠ 0 → (e v).xRep 0 = Λ.weierstrassP (w807012 p Λ v) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have w357838 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  obtain ⟨Λ, hΛ, w588651⟩ := w521770 hU hW
  obtain ⟨φ, w398641, w018247, w827762⟩ := w467323 W Λ hΛ
  have w520599 : ∀ a b, a - b ∈ Λ.lattice → φ a = φ b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (w018247 _).mpr h
  let e : (Fin 2 → ZMod p) →+ W.toAffine.Point :=
    { toFun := fun v => φ (w807012 p Λ v)
      map_zero' := by simp [w807012]
      map_add' := fun v w => by
        rw [← map_add]
        apply w520599
        have key := (w962740 Λ (v + w) ((v 0).val + (w 0).val : ℤ)
          ((v 1).val + (w 1).val : ℤ)).mpr ⟨by simp, by simp⟩
        have hsum : w807012 p Λ v + w807012 p Λ w =
            (((((v 0).val + (w 0).val : ℤ)) : ℂ) * Λ.ω₂ -
              ((((v 1).val + (w 1).val : ℤ)) : ℂ) * Λ.ω₁) / p := by
          simp only [w807012]
          push_cast
          ring
        rw [hsum]
        exact key }
  have w441061 : ∀ v, φ (w807012 p Λ v) = 0 → v = 0 := fun v h => by
    have w573381 := (w962740 Λ v 0 0).mp (by simpa using (w018247 _).mp h)
    funext i
    fin_cases i
    · simpa using w573381.1
    · simpa using w573381.2
  have hsurj : ∀ T : W.toAffine.Point, p • T = 0 → T ∈ e.range := by
    intro T hT
    obtain ⟨z, rfl⟩ := w398641 T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← w018247, ← nsmul_eq_mul, map_nsmul]
      exact hT
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
    rw [AddMonoidHom.mem_range]
    refine ⟨![(n : ZMod p), ((-m : ℤ) : ZMod p)], ?_⟩
    change φ _ = φ z
    apply w520599
    have hz' : z = ((n : ℂ) * Λ.ω₂ - ((-m : ℤ) : ℂ) * Λ.ω₁) / p := by
      rw [eq_div_iff w357838]
      push_cast
      linear_combination -hmn
    rw [hz']
    exact (w962740 Λ _ n (-m)).mpr ⟨rfl, rfl⟩
  exact ⟨Λ, e, hΛ, w588651, (injective_iff_map_eq_zero e).mpr w441061, hsurj,
    fun v w573381 => w827762 _ fun h => w573381 (w441061 v ((w018247 _).mpr h))⟩

end w387988
