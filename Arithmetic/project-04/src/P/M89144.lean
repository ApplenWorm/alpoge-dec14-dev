module
public import P.M66912
public import P.M25666

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma w573089 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma w521151 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) {z : ℂ} :
    z ∈ (w177084 τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := w573089 Λ
  simp only [PeriodPair.mem_lattice, w177084, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private noncomputable def w741349 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.lattice ≃ (w177084 τ).lattice where
  toFun l := ⟨l / Λ.ω₂, (w521151 hτ).2 <| by
    rw [mul_div_cancel₀ _ (w573089 Λ)]; exact l.2⟩
  invFun l := ⟨Λ.ω₂ * l, (w521151 hτ).1 l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ (w573089 Λ)
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ (w573089 Λ)

private lemma w435849 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (n : ℕ) :
    (w177084 τ).G n = Λ.ω₂ ^ n * Λ.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (w741349 hτ).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / Λ.ω₂ : ℂ) ^ n)⁻¹ = Λ.ω₂ ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma w823054 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    (w177084 τ).weierstrassP z = Λ.ω₂ ^ 2 * Λ.weierstrassP (Λ.ω₂ * z) := by
  have hc := w573089 Λ
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (w741349 hτ).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (z - (l : ℂ) / Λ.ω₂) ^ 2 - 1 / ((l : ℂ) / Λ.ω₂) ^ 2 =
    Λ.ω₂ ^ 2 * (1 / (Λ.ω₂ * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show z - (l : ℂ) / Λ.ω₂ = (Λ.ω₂ * z - l) / Λ.ω₂ by
    rw [sub_div, mul_div_cancel_left₀ _ hc]]
  simp only [div_pow, one_div_div]
  ring

noncomputable def w267276 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (k : Fin 3) (a : Fin 2 → ZMod p) : L :=
  match k with
  | 0 => algebraMap F L W.c₄ * algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) /
      algebraMap F L W.Δ
  | 1 => algebraMap F L W.c₄ ^ 2 * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 / algebraMap F L W.Δ
  | 2 => algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 / algebraMap F L W.Δ

theorem w667558 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ι (w267276 P.e k a) = w709496 k p a P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := w573089 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.g₂, WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [PeriodPair.g₃, WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have w538917 : w235363 P.τ = Λ.ω₂ ^ 4 * ι (algebraMap F L W.c₄) := by
    rw [w235363, PeriodPair.g₂, w435849 hτ]
    linear_combination (12 * Λ.ω₂ ^ 4) * hg₂
  have w664067 : w325411 P.τ = Λ.ω₂ ^ 6 * ι (algebraMap F L W.c₆) := by
    rw [w325411, PeriodPair.g₃, w435849 hτ]
    linear_combination (216 * Λ.ω₂ ^ 6) * hg₃
  have w870431 : w062041 P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [w062041, w538917, w664067]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : w102959 p a P.τ =
      Λ.ω₂ ^ 2 * (ι ((P.e a).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    rw [w102959, w823054 hτ, hx a ha, w030968]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  fin_cases k <;>
    simp only [w267276, w709496, map_div₀, map_mul, map_add, map_pow, map_ofNat, w538917,
      w664067, w870431, hX] <;>
    field_simp

end w387988
