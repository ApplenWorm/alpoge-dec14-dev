import P.M84505
import P.M27544

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module Filter WithZero
open w285463 w285463.v861911 w478512
open scoped Classical

namespace w186171

theorem w735181 (h : w090445) {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
    (P : v921748 K L) {n : ℕ} (hn : 2 * w236986 K L ≤ n) : ∃ t ∈ w169090 (n • v749107 P), P.1 t = exp (n : ℤ) := by
  have d : (n • v749107 P).degree = n := by simp
  have b := (h K L).1 (n • v749107 P) (by omega)
  have b' := (h K L).1 (n • v749107 P - v749107 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : w169090 (n • v749107 P) ≤ w169090 (n • v749107 P - v749107 P) => by
    have a : v750528 _ ≤ v750528 _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, by simpa using w893083 s1 s2⟩

theorem v498324 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [w523590 K L] {P : v921748 K L} {n : ℕ}
    {t : L} (h : t ∈ w169090 (n • v749107 P)) : (w269440 K t)⁻.degree ≤ n := by
  rcases eq_or_ne t 0 with rfl | t0
  · simp [w955982]
  have a : (w269440 K t)⁻ ≤ n • v749107 P := sup_le (neg_le_iff_add_nonneg'.2 ((w756711 t0).1 h))
    (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) n)
  have := w094055.w073840 (sub_nonneg.2 a)
  have d : (n • v749107 P).degree = n := by simp
  rw [map_sub] at this
  omega

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}
  {M : IntermediateField K Ω}

theorem w109731 (hl : v146281 𝒰 ℓ) (w : ∀ k, L k) : ℓ w⁻¹ = (ℓ w)⁻¹ := by
  by_cases c : ℓ w = 0
  · rw [c, inv_zero]
    exact (hl.2 _).2 (((hl.2 _).1 c).mono fun k a => by simp [a])
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one ℓ, w490561.v453672 hl]
    exact (Ultrafilter.eventually_not.2 fun a => c ((hl.2 _).2 a)).mono fun k a => inv_mul_cancel₀ a

theorem w222192 (hl : v146281 𝒰 ℓ) (w : ∀ k, L k) (n : ℤ) : ℓ (w ^ n) = ℓ w ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, w109731 hl, map_pow]

theorem w738680 (hl : v146281 𝒰 ℓ) (P : ∀ k, ValuationSubring (L k)) :
    ∃ R : ValuationSubring Ω, ∀ w, ℓ w ∈ R ↔ ∀ᶠ k in 𝒰, w k ∈ P k := by
  let A : Subring (∀ k, L k) :=
    { carrier := {w | ∀ᶠ k in 𝒰, w k ∈ P k}
      mul_mem' := fun a b => (Eventually.and a b).mono fun _ c => mul_mem c.1 c.2
      one_mem' := Eventually.of_forall fun _ => one_mem _
      add_mem' := fun a b => (Eventually.and a b).mono fun _ c => add_mem c.1 c.2
      zero_mem' := Eventually.of_forall fun _ => zero_mem _
      neg_mem' := fun a => Eventually.mono a fun _ c => neg_mem c }
  refine ⟨⟨A.map ℓ, fun z => ?_⟩, fun w => ⟨?_, fun a => ⟨w, a, rfl⟩⟩⟩
  · obtain ⟨w, rfl⟩ := hl.1 z
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun k => (P k).mem_or_inv_mem (w k))).imp
      (fun a => ⟨w, a, rfl⟩) fun a => ⟨w⁻¹, a, w109731 hl w⟩
  · rintro ⟨w', a, b⟩
    exact (Eventually.and a ((w490561.v453672 hl).1 b)).mono fun k c => c.2 ▸ c.1

theorem w681775 (hl : v146281 𝒰 ℓ) {P : ∀ k, v921748 (E k) (L k)} {Q : v921748 K M}
    (h : ∀ (z : M) w, z = ℓ w → (Q.1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1)) {τ : M} {t : ∀ k, L k} (ht : τ = ℓ t)
    (h1 : ∀ k, (P k).1 (t k) = exp (-1)) (z : M) (w : ∀ k, L k) (n : ℤ) (hz : z = ℓ w) :
    Q.1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n := by
  have w641148 : ¬ (exp (-1) : ℤᵐ⁰)⁻¹ ≤ 1 := by
    rw [← exp_neg, ← exp_zero, exp_le_exp]; omega
  have small : ∀ x : ℤᵐ⁰, ¬ x⁻¹ ≤ 1 → 0 < x ∧ x ≤ exp (-1) := fun x a => by
    have x0 : 0 < x := zero_lt_iff.2 fun c => by simp [c] at a
    exact ⟨x0, w094055.v277543.1 (by rwa [inv_le_one₀ x0, not_le] at a)⟩
  have inv : ∀ (z : M) w, z = ℓ w → ((z⁻¹ : M) : Ω) = ℓ w⁻¹ := fun z w a => by rw [w109731 hl, ← a]; rfl
  obtain ⟨a0, a1⟩ := small (Q.1 τ) fun a => by
    obtain ⟨k, c⟩ := ((h _ _ (inv _ _ ht)).1 (by rwa [map_inv₀])).exists
    rw [Pi.inv_apply, map_inv₀, h1] at c
    exact w641148 c
  obtain ⟨u, hu⟩ := hl.1 (Q.u : M)
  have b : ∀ᶠ k in 𝒰, ¬ (P k).1 (u⁻¹ k) ≤ 1 := Ultrafilter.eventually_not.2 fun a => by
    have := (h _ _ (inv _ _ hu.symm)).2 a
    rw [map_inv₀, w579374] at this
    exact w641148 this
  have c := (h (Q.u * τ⁻¹) (u * t⁻¹) (by rw [map_mul, ← inv _ _ ht, hu]; rfl)).2 (b.mono fun k a => by
    rw [Pi.inv_apply, map_inv₀] at a
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv₀, h1, mul_inv_le_iff₀ exp_pos, one_mul]
    exact (small _ a).2)
  rw [map_mul, map_inv₀, mul_inv_le_iff₀ a0, one_mul, w579374] at c
  have q := le_antisymm a1 c
  have key : ∀ x : ℤᵐ⁰, x * exp (-1) ^ n ≤ 1 ↔ x ≤ exp n := fun x => by
    rw [← exp_zsmul, smul_neg, smul_eq_mul, mul_one, exp_neg, mul_inv_le_iff₀ exp_pos, one_mul]
  have := h (z * τ ^ n) (w * t ^ n) (by
    rw [map_mul, w222192 hl, ← ht, ← hz]; exact (map_mul M.val _ _).trans (by rw [map_zpow₀]; rfl))
  simpa only [Pi.mul_apply, Pi.pow_apply, map_mul, map_zpow₀, q, h1, key] using this

variable [∀ k, IsAlgClosed (E k)] [∀ k, w523590 (E k) (L k)]

theorem w997358 (hM : w465722 𝒰 E ℓ M) {P : ∀ k, v921748 (E k) (L k)} {n : ℕ} {w : ∀ k, L k}
    (h : ∀ k, w k ∈ w169090 (n • v749107 (P k))) : ℓ w ∈ M := hM.bounded n w (.of_forall fun k => v498324 (h k))

theorem w718779 [∀ k, CharZero (E k)] [IsAlgClosed K] (h : w090445) (he : v146281 𝒰 e) (hl : v146281 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) {g : ℕ}
    (hg : ∀ k, w236986 (E k) (L k) = g) (hM : w465722 𝒰 E ℓ M) (P : ∀ k, v921748 (E k) (L k)) : ∃ Q : v921748 K M,
      ∀ (z : M) w (n : ℤ), z = ℓ w → (Q.1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n) := by
  have := hM.fn
  choose a a1 a2 using fun k => w735181 h (P k) (n := 2 * g) (by rw [hg])
  choose b w747348 w583709 using fun k => w735181 h (P k) (n := 2 * g + 1) (by rw [hg]; omega)
  obtain ⟨R, hR⟩ := w738680 hl fun k => (P k).1.valuationSubring
  obtain ⟨Q, hQ⟩ := w336342 (k := K) (R.comap (algebraMap M Ω)) (fun c => by
    have m : (⟨_, w997358 hM w747348⟩ : M) ∈ R.comap (algebraMap M Ω) := c ▸ trivial
    obtain ⟨k, c⟩ := ((hR b).1 m).exists
    rw [Valuation.mem_valuationSubring_iff, w583709, ← exp_zero, exp_le_exp] at c
    omega) fun c => by
      obtain ⟨c, rfl⟩ := he.1 c
      exact (congrArg (· ∈ R) (hc c)).mpr ((hR _).2 (.of_forall fun k => w425345 _ _))
  refine ⟨Q, w681775 hl (fun z w hz => ?_) (τ := ⟨_, w997358 hM a1⟩ * (⟨_, w997358 hM w747348⟩ : M)⁻¹)
    (t := a * b⁻¹) (by rw [map_mul, w109731 hl]; rfl) fun k => ?_⟩
  · exact (hQ z).symm.trans ((congrArg (· ∈ R) hz).to_iff.trans (hR w))
  · rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv₀, a2, w583709, ← exp_neg, ← exp_add]
    congr 1
    omega

end w186171

end w439130.v240138.w692647
