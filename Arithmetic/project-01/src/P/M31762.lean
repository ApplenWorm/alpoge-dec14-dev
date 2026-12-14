module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w681870 w561494 NumberField
open scoped nonZeroDivisors

namespace w311567

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem w783390 (O : Set K) : w620455 L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem w084006 {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : w620455 L O ω₁)
    (h₂ : w620455 L O ω₂) : w620455 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem w123169 {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : w620455 L O ω) : w620455 L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

variable [NumberField L]

def w748671 (ω : ⋀[K]^g Ω[K⁄L]) : Submodule (𝓞 L) L where
  carrier := w170831 L (𝓞 L) ω
  zero_mem' := fun O _ _ => by
    rw [map_zero, zero_smul]
    exact w783390 _
  add_mem' := fun {c₁ c₂} h₁ h₂ O hO hR => by
    rw [map_add, add_smul]
    exact w084006 (h₁ O hO hR) (h₂ O hO hR)
  smul_mem' := fun r {c} h O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact w123169 (fun x hx y hy => O.mul_mem hx hy) (hR r) (h O hO hR)

end w311567

open w311567 in
public theorem w070782 : w997902 → w746227 := by
  intro k L K F _ _ _ _ _ _ a ψ w005232 g m n H H' hn hcov hloc hstab hH
  have w607361 : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set N := (w748671 (L := L) (K := K) (m.w876779 L K)).map (LinearMap.mulLeft (𝓞 L) (n : L))
  have w593373 : ∀ y, y ∈ N ↔ ∃ c ∈ w170831 L (𝓞 L) (m.w876779 L K), (n : L) * c = y := fun y =>
    Submodule.mem_map
  obtain ⟨c₀, hc₀, w654677⟩ := k.w925483 L K F a ψ w005232 g m hcov
  have w595136 : N ≠ ⊥ := fun h => by
    have : (n : L) * c₀ ∈ N := (w593373 _).mpr ⟨c₀, hc₀, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact mul_ne_zero w607361 w654677 this
  have hbounds : v798222 a (N : Set L) (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rintro _ hy s
    obtain ⟨c, hc, rfl⟩ := (w593373 _).mp hy
    simpa [map_mul, map_natCast] using hloc c hc s
  obtain ⟨I, hI0, hIN, w795580⟩ := k.w366587 L K F a ψ w005232 g m N H w595136 hbounds hstab
  have hnorm : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 L)⁰ (n : L)⁻¹ * I) =
      ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton,
      show (n : L)⁻¹ = algebraMap ℚ L (n : ℚ)⁻¹ by simp, Algebra.norm_algebraMap, abs_of_nonneg (by positivity),
      inv_pow]
  have w255548 : 0 < FractionalIdeal.absNorm I :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0))
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨FractionalIdeal.spanSingleton _ (n : L)⁻¹ * I, ?_, ?_, ?_⟩
  · intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    have : (0 : ℚ) < ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by positivity
    linarith
  · ext y
    rw [SetLike.mem_coe, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (w593373 z).mp (hIN ▸ hz : z ∈ (N : Set L))
      rwa [inv_mul_cancel_left₀ w607361]
    · intro hy
      refine ⟨(n : L) * y, ?_, (inv_mul_cancel_left₀ w607361 y).symm⟩
      rw [← SetLike.mem_coe, hIN]
      exact (w593373 _).mpr ⟨y, hy, rfl⟩
  · have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
    rw [hnorm, Rat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast w255548.ne'), Rat.cast_inv, Rat.cast_pow,
      Real.log_inv, Real.log_pow, Rat.cast_natCast, add_div, neg_div, mul_div_cancel_left₀ _ hd.ne'] at *
    linarith

end w439130.w611278.v274497
