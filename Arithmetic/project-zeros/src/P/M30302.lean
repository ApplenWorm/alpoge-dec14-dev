import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma w032012 {n : ℕ} (hdvd : n ∣ Units.torsionOrder K)
    (ω : Units.torsion K) (hω : ∀ t : Units.torsion K, t ∈ Subgroup.zpowers ω)
    (a a' : Fin n) (b b' : Fin (Units.rank K) → Fin n) (β : (𝓞 K)ˣ)
    (h : ((ω : (𝓞 K)ˣ) ^ (a : ℕ) * ∏ i, Units.fundSystem K i ^ (b i : ℕ)) *
      ((ω : (𝓞 K)ˣ) ^ (a' : ℕ) * ∏ i, Units.fundSystem K i ^ (b' i : ℕ))⁻¹ = β ^ n) :
    a = a' ∧ b = b' := by
  obtain ⟨⟨t, m⟩, hβ, -⟩ := Units.exist_unique_eq_mul_prod K β
  obtain ⟨p, -, huniq⟩ := Units.exist_unique_eq_mul_prod K (((ω : (𝓞 K)ˣ) ^ (a : ℕ) *
    ∏ i, Units.fundSystem K i ^ (b i : ℕ)) *
      ((ω : (𝓞 K)ˣ) ^ (a' : ℕ) * ∏ i, Units.fundSystem K i ^ (b' i : ℕ))⁻¹)
  have e1 := huniq (ω ^ (((a : ℕ) : ℤ) - ((a' : ℕ) : ℤ)),
    fun i ↦ ((b i : ℕ) : ℤ) - ((b' i : ℕ) : ℤ)) (by
    simp only
    rw [mul_inv, mul_mul_mul_comm]
    congr 1
    · simp [zpow_sub, zpow_natCast]
    · simp [zpow_sub, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib])
  have e2 := huniq (t ^ n, fun i ↦ (n : ℤ) * m i) (by
    simp only
    rw [h, hβ, mul_pow, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_natCast, ← zpow_mul, mul_comm])
  rw [← e2, Prod.mk.injEq] at e1
  obtain ⟨hA, hB⟩ := e1
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hω t)
  have w472461 : orderOf ω = Units.torsionOrder K := orderOf_eq_card_of_forall_mem_zpowers hω
  have h1 : ω ^ ((((a : ℕ) : ℤ) - ((a' : ℕ) : ℤ)) - (n : ℤ) * j) = 1 := by
    rw [zpow_sub, hA, ← hj, ← zpow_natCast, ← zpow_mul, mul_comm j (n : ℤ), mul_inv_cancel]
  rw [← orderOf_dvd_iff_zpow_eq_one, w472461] at h1
  have hn1 : (n : ℤ) ∣ ((a : ℕ) : ℤ) - ((a' : ℕ) : ℤ) := by
    have := (Int.natCast_dvd_natCast.mpr hdvd).trans h1
    have h2 : (n : ℤ) ∣ (n : ℤ) * j := dvd_mul_right _ _
    simpa using dvd_add this h2
  have ha := Int.eq_zero_of_abs_lt_dvd hn1 (abs_lt.mpr ⟨by omega, by omega⟩)
  refine ⟨Fin.ext (by omega), funext fun i ↦ Fin.ext ?_⟩
  have hi := congrFun hB i
  have hn2 : (n : ℤ) ∣ ((b i : ℕ) : ℤ) - ((b' i : ℕ) : ℤ) := ⟨m i, hi⟩
  have hb := Int.eq_zero_of_abs_lt_dvd hn2 (abs_lt.mpr ⟨by omega, by omega⟩)
  omega


theorem w766351 {n : ℕ} (hn : 0 < n) (hdvd : n ∣ Units.torsionOrder K) :
    ∃ F : Finset (𝓞 K)ˣ, n ^ (Units.rank K + 1) ≤ F.card ∧
      ∀ x ∈ F, ∀ y ∈ F, (∃ β : (𝓞 K)ˣ, x * y⁻¹ = β ^ n) → x = y := by
  classical
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Units.torsion K)
  let f : Fin n × (Fin (Units.rank K) → Fin n) → (𝓞 K)ˣ := fun p ↦
    (ω : (𝓞 K)ˣ) ^ (p.1 : ℕ) * ∏ i, Units.fundSystem K i ^ (p.2 i : ℕ)
  have hinj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have := w032012 hdvd ω hω a a' b b' 1 (by
      simp only [f] at hab
      rw [hab, mul_inv_cancel, one_pow])
    rw [this.1, this.2]
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ, mul_comm]
  · intro x hx y hy ⟨β, hβ⟩
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨a', b'⟩, -, rfl⟩ := Finset.mem_image.mp hy
    have := w032012 hdvd ω hω a a' b b' β hβ
    rw [this.1, this.2]

end

end v648205.w538264.w107924
