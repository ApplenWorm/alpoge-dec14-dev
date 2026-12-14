import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w978276

def v832321 (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ∃ M, ∀ p, ‖f p‖ ≤ M}
  mul_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro f h ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' := fun c => ⟨‖c‖, fun p => by simp⟩

def w536605 {g : ℕ} (C : w569116 ℂ g) (q l : ℕ) : ℂ := (if l = q then 1 else 0) - (C.f l).coeff (-(q : ℤ))

theorem w595424 {g : ℕ} (C : w569116 ℂ g) (a : Fin g) (l : ℕ) (hl : 1 ≤ l) :
    (v066965 C a).coeff ((l : ℤ) - 1) = w536605 C (v585129 C a) l := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [this, v066965, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  rfl

theorem v891008 (w686387 : w325526) {g : ℕ} (C : w569116 ℂ g) (hC : C.v225906) (y : ℂ⸨X⸩) (hy : y ∈ C.ring)
    (k : ℕ) (hk : ∀ n < -(k : ℤ), y.coeff n = 0) (q : ℕ) :
    ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * w536605 C q l = 0 := by
  have h := (w686387 g ℂ C hC).2.1 y hy k hk
  have hq : y.coeff (-(q : ℤ)) =
      ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * (C.f l).coeff (-(q : ℤ)) := by
    conv_lhs => rw [h]
    rw [HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  simp only [w536605, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ← hq]
  split_ifs with hq'
  · ring
  · rw [hk (-(q : ℤ)) (by simp at hq'; omega)]
    ring

theorem w001678 (w436837 : w541206.w857110) {g : ℕ} {C C' C'' : w569116 ℂ g} {μ ν : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.v463352 C' μ Φ) (h2 : C'.v463352 C'' ν Ψ) :
    C.v463352 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((w436837 ℂ).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem w485366 (w436837 : w541206.w857110) {g : ℕ} {C C' : w569116 ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h1 : C.v463352 C' μ Φ) : C'.v463352 C μ⁻¹ Φ.symm := by
  refine ⟨(((w436837 ℂ).2 μ).2 Φ h1.1).1, ?_⟩
  rw [← h1.2, Subalgebra.map_map]
  have : ((Φ.symm : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)) = AlgHom.id ℂ ℂ⸨X⸩ :=
    AlgHom.ext fun x => Φ.symm_apply_apply x
  rw [this, Subalgebra.map_id]

theorem w168903 (w686387 : w325526) {g : ℕ} (C : w569116 ℂ g) (hC : C.v225906) (hE : C.v307400)
    (z : ℂ⸨X⸩) (hz : z ∈ C.ring) (k : ℕ) (hk : ∀ n < -(k : ℤ), z.coeff n = 0) (w009056 : k ∈ C.w658876) :
    z.coeff (-(k : ℤ)) = 0 := by
  have h := (w686387 g ℂ C hC).2.1 z hz k hk
  rw [h, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [HahnSeries.coeff_smul]
  rcases eq_or_ne j k with rfl | hjk
  · rw [hC.zero j w009056]; simp
  · have hj' : j < k := by simp at hj; omega
    have : (C.f j).coeff (-(k : ℤ)) = C.c j (-(k : ℤ) + j) := by simp [w569116.c]
    rw [this, hE j _ (by omega)]; simp

end w978276

namespace w978276

theorem w313836 (w204204 : w527779) {g : ℕ} (C : w569116 ℂ g) (hC : C.v225906) :
    C.w658876 = Finset.univ.image (v585129 C) ∧ Function.Injective (v585129 C) := by
  obtain ⟨-, hmono, hrange⟩ := (w204204 g C hC).2.2.1
  refine ⟨?_, hmono.injective⟩
  ext l
  have := congrArg (l ∈ ·) hrange
  simp only [Set.mem_range, Finset.mem_coe] at this
  simp [this]

theorem w465349 (w686387 : w325526) (w436837 : w541206.w857110) {g : ℕ} {C C' E : w569116 ℂ g} {μ : ℂˣ}
    {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (w553929 : C.v225906) (hCe : C.v307400) (hiso : C.v463352 C' μ Φ)
    (w960514 : E.v225906) (w748464 : E.v307400) (w633072 : E.ring = C'.ring) : E.w658876 = C.w658876 := by
  have hsub : C.w658876 ⊆ E.w658876 := by
    intro k hk
    by_contra hk'
    have hy : E.f k ∈ C'.ring := w633072 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hiso.2] at hy
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 hy
    have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
      have := w748464 k (n + k) (by omega)
      simpa [w569116.c] using this
    have hch := (((w436837 ℂ).2 μ).2 Φ hiso.1).1 (-(k : ℤ)) (E.f k) hyk
    have hzs : Φ.symm (E.f k) = z := by
      rw [← hzy]; exact Φ.symm_apply_apply z
    rw [hzs] at hch
    have h1 : (E.f k).coeff (-(k : ℤ)) = 1 := by
      rw [w960514.w730648 k hk' k hk']; simp
    have h0 := w168903 w686387 C w553929 hCe z hz k hch.1 hk
    rw [hch.2, h1, mul_one] at h0
    exact Units.ne_zero _ h0
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [w960514.card, w553929.card])).symm

theorem w795738 {g : ℕ} (E : w569116 ℂ g) (w960514 : E.v225906) (w748464 : E.v307400) (w076372 : Fin g → ℕ)
    (hG : E.w658876 = Finset.univ.image w076372) (hinj : Function.Injective w076372) (k : ℕ) (hk : k ∉ E.w658876)
    (F : ℕ → ℂ) : ∑ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      F k + ∑ b, (E.f k).coeff (-(w076372 b : ℤ)) * F (w076372 b) := by
  have h1 : ∀ l ∈ Finset.range (k + 1), (E.f k).coeff (-(l : ℤ)) * F l =
      (if l = k then F l else 0) + (if l ∈ E.w658876 then (E.f k).coeff (-(l : ℤ)) * F l else 0) := by
    intro l _
    by_cases hl : l ∈ E.w658876
    · have : l ≠ k := by rintro rfl; exact hk hl
      simp [hl, this]
    · rw [w960514.w730648 k hk l hl]
      by_cases hlk : l = k
      · subst hlk; simp [hl]
      · simp [hl, hlk]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (k + 1)) k F,
    if_pos (by simp), ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_subset (s₂ := E.w658876) (fun l hl => (Finset.mem_filter.1 hl).2)]
  · rw [hG, Finset.sum_image (fun a _ b _ h => hinj h)]
  · intro l hl hl'
    have hlk : k < l := by
      by_contra h
      exact hl' (Finset.mem_filter.2 ⟨by simp; omega, hl⟩)
    have := w748464 k (-(l : ℤ) + k) (by omega)
    simp only [w569116.c] at this
    rw [show -(l : ℤ) + k - k = -(l : ℤ) by ring] at this
    rw [this, zero_mul]

theorem w821313 (w686387 : w325526) {g : ℕ} (E C' : w569116 ℂ g) (w960514 : E.v225906) (w748464 : E.v307400)
    (hC' : C'.v225906) (w633072 : E.ring = C'.ring) (w076372 : Fin g → ℕ)
    (hG : E.w658876 = Finset.univ.image w076372) (hinj : Function.Injective w076372) (k : ℕ) (hk : k ∉ E.w658876)
    (n : ℤ) : (E.f k).coeff n =
      (C'.f k).coeff n + ∑ b, (E.f k).coeff (-(w076372 b : ℤ)) * (C'.f (w076372 b)).coeff n := by
  have hy : E.f k ∈ C'.ring := w633072 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := w748464 k (n + k) (by omega)
    simpa [w569116.c] using this
  have h := (w686387 g ℂ C' hC').2.1 _ hy k hyk
  conv_lhs => rw [h]
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  exact w795738 E w960514 w748464 w076372 hG hinj k hk _

theorem w145637 (w686387 : w325526) {g : ℕ} (E C' : w569116 ℂ g) (w960514 : E.v225906) (w748464 : E.v307400)
    (hC' : C'.v225906) (w633072 : E.ring = C'.ring) (w076372 : Fin g → ℕ)
    (hG : E.w658876 = Finset.univ.image w076372) (hinj : Function.Injective w076372) (k : ℕ) (hk : k ∉ E.w658876)
    (q : ℕ) : w536605 C' q k + ∑ b, (E.f k).coeff (-(w076372 b : ℤ)) * w536605 C' q (w076372 b) = 0 := by
  have hy : E.f k ∈ C'.ring := w633072 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
  have hyk : ∀ n < -(k : ℤ), (E.f k).coeff n = 0 := fun n hn => by
    have := w748464 k (n + k) (by omega)
    simpa [w569116.c] using this
  rw [← w795738 E w960514 w748464 w076372 hG hinj k hk]
  exact v891008 w686387 C' hC' _ hy k hyk q

theorem w783438 (w686387 : w325526) (w204204 : w527779) {g : ℕ} (E C' : w569116 ℂ g) (w960514 : E.v225906)
    (w748464 : E.v307400) (hC' : C'.v225906) (w633072 : E.ring = C'.ring) (w076372 : Fin g → ℕ)
    (hG : E.w658876 = Finset.univ.image w076372) (hinj : Function.Injective w076372) :
    (Matrix.of fun a b : Fin g => w536605 C' (v585129 C' a) (w076372 b)).det ≠ 0 := by
  intro w557112
  obtain ⟨c, hc0, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 w557112
  set ω : ℕ → ℂ := fun l => ∑ a, c a * w536605 C' (v585129 C' a) l with hω
  have w675979 : ∀ b, ω (w076372 b) = 0 := fun b => by
    have := congrFun hcM b
    simpa [Matrix.vecMul, dotProduct, hω] using this
  have w038838 : ∀ l, ω l = 0 := by
    intro l
    by_cases hl : l ∈ E.w658876
    · rw [hG] at hl
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
      exact w675979 b
    · have h := fun a => w145637 w686387 E C' w960514 w748464 hC' w633072 w076372 hG hinj l hl (v585129 C' a)
      have hsum : ∑ a, c a * (w536605 C' (v585129 C' a) l +
          ∑ b, (E.f l).coeff (-(w076372 b : ℤ)) * w536605 C' (v585129 C' a) (w076372 b)) = 0 := by
        simp [h]
      rw [show (∑ a, c a * (w536605 C' (v585129 C' a) l +
          ∑ b, (E.f l).coeff (-(w076372 b : ℤ)) * w536605 C' (v585129 C' a) (w076372 b))) =
          ω l + ∑ b, (E.f l).coeff (-(w076372 b : ℤ)) * ω (w076372 b) by
        simp only [hω, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring] at hsum
      simpa [w675979] using hsum
  apply hc0
  funext a'
  have w328243 : v585129 C' a' ∈ C'.w658876 := by
    rw [(w313836 w204204 C' hC').1]; simp
  have := w038838 (v585129 C' a')
  simp only [hω, w536605, hC'.zero _ w328243, HahnSeries.coeff_zero, sub_zero] at this
  have w376249 := (w313836 w204204 C' hC').2
  simpa [w376249.eq_iff, eq_comm] using this

end w978276

namespace w978276

open scoped Matrix

theorem v779970 (w686387 : w325526) (w204204 : w527779) (w436837 : w541206.w857110) (w530436 : w032881)
    (w482950 : w589792) {g : ℕ} {C C' : w569116 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (w553929 : C.v225906) (hCe : C.v307400) (hiso : C.v463352 C' μ Φ) (w411446 : C'.v225906)
    (q w076372 : Fin g → ℕ) (G : Finset ℕ) (hq : v585129 C' = q) (hp : v585129 C = w076372) (w415612 : C.w658876 = G) :
    ∃ w557112 : (Matrix.of fun a b : Fin g => w536605 C' (q a) (w076372 b)).det ≠ 0,
      ∃ (E : w569116 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.v225906 ∧ E.v307400 ∧ E.w658876 = G ∧
        C.v463352 E (μ * Units.mk0 _ w557112) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => w536605 C' (q a) (w076372 b)).det ^ (n + 1) *
            C'.c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => w536605 C' (q a) (w076372 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g => w536605 C' (q a) (w076372 b)).adjugate *ᵥ
              fun a => w536605 C' (q a) k) b * (C'.f (w076372 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := by
  subst hq hp w415612
  obtain ⟨w465394, w207760, w977559, w497056⟩ := (w530436 ℂ g C' 1 w411446).2.1 AlgEquiv.refl (w436837 ℂ).1
  have w633072 : w465394.ring = C'.ring := by
    rw [← w497056.2]
    have : ((AlgEquiv.refl : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) = AlgHom.id ℂ _ :=
      AlgHom.ext fun _ => rfl
    rw [this, Subalgebra.map_id]
  have w473837 := w465349 w686387 w436837 w553929 hCe hiso w207760 w977559 w633072
  obtain ⟨w498175, hinj⟩ := w313836 w204204 C w553929
  have hG : w465394.w658876 = Finset.univ.image (v585129 C) := w473837.trans w498175
  have w557112 := w783438 w686387 w204204 w465394 C' w207760 w977559 w411446 w633072 (v585129 C) hG hinj
  set M := Matrix.of fun a b : Fin g => w536605 C' (v585129 C' a) (v585129 C b) with w357003
  obtain ⟨E, w761791, w960514, w890153, w822071, -, -, -, hex⟩ := (w482950 ℂ g w465394 w207760).2.2.2.2.1 (Units.mk0 _ w557112)
  have w581573 := w001678 w436837 (w001678 w436837 hiso w497056) w822071
  rw [mul_one] at w581573
  refine ⟨w557112, E, _, w960514, hex w977559, w890153.1.trans w473837, w581573, ?_, ?_, ?_, ?_⟩
  · intro k w hk
    rw [w890153.2, w569116.c, w207760.zero k (w473837 ▸ hk)]
    simp
  · intro k w hw
    rw [w890153.2, w977559 k w hw, mul_zero]
  · intro k hk
    rw [w890153.2, w569116.c]
    have := w207760.w730648 k (w473837 ▸ hk) k (w473837 ▸ hk)
    simp only [zero_sub, zpow_zero, Units.val_one, one_mul]
    rw [this, if_pos rfl]
  · intro k n hk
    have w532320 : k ∉ w465394.w658876 := w473837 ▸ hk
    set x : Fin g → ℂ := fun b => (w465394.f k).coeff (-(v585129 C b : ℤ)) with hx
    set u : Fin g → ℂ := fun a => w536605 C' (v585129 C' a) k with hu
    have w006910 : M *ᵥ x = -u := by
      funext a
      have := w145637 w686387 w465394 C' w207760 w977559 w411446 w633072 (v585129 C) hG hinj k w532320 (v585129 C' a)
      simp only [Matrix.mulVec, dotProduct, w357003, Matrix.of_apply, Pi.neg_apply, hx, hu]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      rw [← this]
      congr 1
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdx : M.det • x = -(M.adjugate *ᵥ u) := by
      rw [← Matrix.mulVec_neg, ← w006910, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [w890153.2, w569116.c, w821313 w686387 w465394 C' w207760 w977559 w411446 w633072 (v585129 C) hG hinj k w532320]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mk0]
    have hb : ∀ b, M.det * x b = -(M.adjugate *ᵥ u) b := fun b => by
      have := congrFun hdx b
      simpa using this
    rw [mul_add, pow_succ, Finset.mul_sum]
    have hsum : ∀ b ∈ Finset.univ, M.det ^ n * M.det * ((w465394.f k).coeff (-(v585129 C b : ℤ)) *
        (C'.f (v585129 C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) =
        -(M.det ^ n * ((M.adjugate *ᵥ u) b * (C'.f (v585129 C b)).coeff (((n + 1 : ℕ) : ℤ) - k))) :=
      fun b _ => by
        have := hb b
        simp only [hx] at this
        linear_combination (M.det ^ n * (C'.f (v585129 C b)).coeff (((n + 1 : ℕ) : ℤ) - k)) * this
    rw [Finset.sum_congr rfl hsum, Finset.sum_neg_distrib, w569116.c, Finset.mul_sum]
    ring

end w978276

namespace w978276

open scoped Matrix

theorem w481029 {g : ℕ} {C D : w569116 ℂ g} (h : C.w658876 = D.w658876) : v585129 C = v585129 D := by
  funext a
  simp only [v585129, h]

theorem w414413 {g : ℕ} (C' C0 : w569116 ℂ g) (h : ∀ b, 1 ≤ v585129 C0 b) :
    v015178 C' C0 = (Matrix.of fun a b : Fin g => w536605 C' (v585129 C' a) (v585129 C0 b)).det := by
  unfold v015178
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  exact w595424 C' a _ (h b)

theorem w509576 {P : Type} (c : ℂ) : (fun _ : P => c) ∈ v832321 P := ⟨‖c‖, fun _ => le_rfl⟩

theorem w003254 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ v832321 P) :
    (fun p => ∑ i ∈ s, f i p) ∈ v832321 P := by
  rw [← Finset.sum_fn]
  exact Subalgebra.sum_mem _ h

theorem w223054 {P ι : Type} (s : Finset ι) (f : ι → P → ℂ) (h : ∀ i ∈ s, f i ∈ v832321 P) :
    (fun p => ∏ i ∈ s, f i p) ∈ v832321 P := by
  rw [← Finset.prod_fn]
  exact Subalgebra.prod_mem _ h

theorem w955470 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ v832321 P) : (fun p => (M p).det) ∈ v832321 P := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact w003254 _ (fun σ p => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M p (σ i) i) fun σ _ =>
    (v832321 P).mul_mem (w509576 _) (w223054 _ (fun i p => M p (σ i) i) fun i _ => h _ _)

theorem w471619 {P n : Type} [Fintype n] [DecidableEq n] (M : P → Matrix n n ℂ)
    (h : ∀ a b, (fun p => M p a b) ∈ v832321 P) (i j : n) : (fun p => (M p).adjugate i j) ∈ v832321 P := by
  simp only [Matrix.adjugate_apply]
  apply w955470
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact w509576 _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

abbrev w300491 (ε : ℝ) : Type := {s : ℂ // s ∈ ball (0 : ℂ) ε ∧ s ≠ 0}

end w978276

theorem w978276 : w370997 := by
  intro e w204204 g C C' μ j w hg hdisc w000881
  have w686387 := e.w357698
  have w436837 := e.w700253
  obtain ⟨r, hr, hdiff, w887369⟩ := hdisc
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 w000881
  set ε := min ε₁ (r / 2) with w262948
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have w167635 : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (C s).v225906 ∧ (C s).v307400 ∧ (C s).v645707 ∧
      (C s).w658876 = (C 0).w658876 ∧ ∃ Φ, (C s).v463352 (C' s) (μ s) Φ :=
    fun s hs hs0 => hsub ⟨ball_subset_ball (min_le_left _ _) hs, hs0⟩
  have w714305 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ ball (0 : ℂ) r := fun s hs =>
    ball_subset_ball ((min_le_right _ _).trans (by linarith)) hs
  have w426376 : ∀ s ∈ ball (0 : ℂ) ε, s ∈ closedBall (0 : ℂ) (r / 2) := fun s hs =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
  have hs0 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε ∧ ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    constructor
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  set G := (C 0).w658876 with w281082
  set q := v585129 (C' 0) with w072005
  set w076372 := v585129 (C 0) with w960297
  have w580868 : ∀ b, 1 ≤ w076372 b := by
    obtain ⟨w573381, -, -, hg0, -⟩ := w167635 _ hs0.1 hs0.2
    intro b
    have hmem : v585129 (C ((ε / 2 : ℝ) : ℂ)) b ∈ (C ((ε / 2 : ℝ) : ℂ)).w658876 := by
      rw [(w978276.w313836 w204204 _ w573381).1]; simp
    rw [w978276.w481029 hg0] at hmem
    exact (w573381.range _ hmem).1
  have w346771 : ∀ s ∈ ball (0 : ℂ) r,
      v015178 (C' s) (C 0) =
        (Matrix.of fun a b : Fin g => w978276.w536605 (C' s) (q a) (w076372 b)).det := by
    intro s hs
    rw [w978276.w414413 _ _ w580868, w978276.w481029 (w887369 s hs).1]
  have w841175 : ∀ a b, AnalyticAt ℂ (fun s => w978276.w536605 (C' s) (q a) (w076372 b)) 0 := by
    intro a b
    have : (fun s => w978276.w536605 (C' s) (q a) (w076372 b)) = fun s =>
        (if w076372 b = q a then (1 : ℂ) else 0) - (C' s).c (w076372 b) (-(q a : ℤ) + w076372 b) := by
      funext s; simp [w978276.w536605, w569116.c]
    rw [this]
    exact analyticAt_const.sub ((hdiff _ _).analyticAt (ball_mem_nhds 0 hr))
  have w258534 : AnalyticAt ℂ
      (fun s =>
        (Matrix.of fun a b : Fin g => w978276.w536605 (C' s) (q a) (w076372 b)).det) 0 := by
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro σ _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => w841175 _ _)
  refine ⟨w258534.congr (Filter.eventually_of_mem (ball_mem_nhds 0 hr)
    fun s hs => (w346771 s hs).symm), ?_⟩
  have hcb : ∀ (l : ℕ) (n : ℤ), (fun p : w978276.w300491 ε => (C' p.1).c l n) ∈
      w978276.v832321 (w978276.w300491 ε) := by
    intro l n
    have hcont : ContinuousOn (fun s => (C' s).c l n) (closedBall (0 : ℂ) (r / 2)) :=
      (hdiff l n).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (w426376 _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (n : ℤ), (fun p : w978276.w300491 ε => ((C' p.1).f l).coeff n) ∈
      w978276.v832321 (w978276.w300491 ε) := by
    intro l n
    have : (fun p : w978276.w300491 ε => ((C' p.1).f l).coeff n) =
        fun p => (C' p.1).c l (n + l) := by
      funext p; simp [w569116.c]
    rw [this]
    exact hcb _ _
  have w808783 : ∀ (q' l : ℕ),
      (fun p : w978276.w300491 ε => w978276.w536605 (C' p.1) q' l) ∈
      w978276.v832321 (w978276.w300491 ε) := fun q' l =>
    (w978276.v832321 _).sub_mem (w978276.w509576 _) (hcf _ _)
  have : Nonempty (w978276.w300491 ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : w978276.w300491 ε,
      ∃ w557112 : (Matrix.of fun a b : Fin g => w978276.w536605 (C' p.1) (q a) (w076372 b)).det ≠ 0,
      ∃ (E : w569116 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.v225906 ∧ E.v307400 ∧ E.w658876 = G ∧
        (C p.1).v463352 E (μ p.1 * Units.mk0 _ w557112) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        ∀ k (n : ℕ), k ∉ G → E.c k ((n + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => w978276.w536605 (C' p.1) (q a) (w076372 b)).det ^ (n + 1) *
            (C' p.1).c k ((n + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => w978276.w536605 (C' p.1) (q a) (w076372 b)).det ^ n *
            ∑ b, ((Matrix.of fun a b : Fin g =>
              w978276.w536605 (C' p.1) (q a) (w076372 b)).adjugate.mulVec
              fun a => w978276.w536605 (C' p.1) (q a) k) b *
                ((C' p.1).f (w076372 b)).coeff (((n + 1 : ℕ) : ℤ) - k) := fun p => by
    obtain ⟨w553929, hCe, -, w376090, Φ, hΦ⟩ := w167635 p.1 p.2.1 p.2.2
    exact w978276.v779970 w686387 w204204 w436837 e.w793905 e.w814691 w553929 hCe hΦ
      (w887369 p.1 (w714305 _ p.2.1)).2 q w076372 G (w978276.w481029 (w887369 _ (w714305 _ p.2.1)).1)
      (w978276.w481029 w376090) w376090
  choose w557112 E Ψ hE using hP
  have w841431 : ∀ a b, (fun p : w978276.w300491 ε =>
      (Matrix.of fun a b : Fin g => w978276.w536605 (C' p.1) (q a) (w076372 b)) a b) ∈
      w978276.v832321 (w978276.w300491 ε) := fun a b => w808783 _ _
  have hdm := w978276.w955470 _ w841431
  have w602840 : ∀ k (w : ℤ),
      (fun p => (E p).c k w) ∈ w978276.v832321 (w978276.w300491 ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact w978276.w509576 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact w978276.w509576 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact w978276.w509576 1
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, w = ((n + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2 k n hk
      rw [this]
      refine (w978276.v832321 _).sub_mem ((w978276.v832321 _).mul_mem
        ((w978276.v832321 _).pow_mem hdm _) (hcb _ _)) ((w978276.v832321 _).mul_mem
        ((w978276.v832321 _).pow_mem hdm _) (w978276.w003254 _ _ fun b _ =>
          (w978276.v832321 _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact w978276.w003254 _ _ fun a _ => (w978276.v832321 _).mul_mem
        (w978276.w471619 _ w841431 _ _) (w808783 _ _)
  obtain ⟨C₀, w841912, w428092⟩ := e.family g (w978276.w300491 ε) (w978276.v832321 _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) w602840
  have w171211 : ∀ (D : w569116 (w978276.v832321 (w978276.w300491 ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (w978276.v832321 _).val.toRingHom)).c k w =
        (D.c k w : w978276.w300491 ε → ℂ) p := fun _ _ _ _ => rfl
  have w838573 : C₀.v307400 := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← w428092 p, w171211] at this
    simpa using this
  have w387345 : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have w026332 : IsUnit (small g : w978276.v832321 (w978276.w300491 ε)) := by
    rw [← map_natCast (algebraMap ℂ (w978276.v832321 (w978276.w300491 ε)))]
    exact (IsUnit.mk0 _ w387345).map _
  obtain ⟨-, ⟨b, N, ⟨⟨-, w606045, w762611, w294089, w569628, -⟩, w815254, -⟩, -⟩, -⟩ :=
    e.normalForm (w978276.v832321 (w978276.w300491 ε)) g C₀ hg w026332 w841912 w838573
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(N.c j w : w978276.w300491 ε → ℂ) p‖ ≤ B := (N.c j w).2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, w936455⟩ := hs
  have hs0 : s ≠ 0 := w936455
  set p : w978276.w300491 ε := ⟨s, hs, hs0⟩ with w218842
  rw [w346771 s (w714305 s hs)]
  refine ⟨w557112 p, ?_⟩
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp
    (w978276.v832321 (w978276.w300491 ε)).val.toRingHom
  obtain ⟨Φ', w312562, w700779⟩ := (((w436837 (w978276.v832321 (w978276.w300491 ε))).2 1).2 w294089
    w569628.1).2.2.1 ℂ ρ
  have hI := ((e.w814691 _ g C₀ w841912).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 w294089 Φ' w606045 w569628 w312562 w700779
  rw [map_one, w428092 p] at hI
  obtain ⟨w466751, -, w270522, -, -⟩ := (e.w814691 _ g N w606045).2.2.2.2.2.1 ℂ ρ
  obtain ⟨w553929, hCe, w177481, w376090, -⟩ := w167635 s hs hs0
  have hchain := w978276.w001678 w436837 (hE p).2.2.2.1 hI
  obtain ⟨D, w921237, w675665, hDs, w793388, -, -, w547519, w739702⟩ :=
    (e.w814691 ℂ g (C s) w553929).2.2.2.2.1 (μ s * Units.mk0 _ (w557112 p) * 1)
  have h1 := w978276.w001678 w436837 (w978276.w485366 w436837 w793388) hchain
  rw [inv_mul_cancel] at h1
  have w003901 : (N.map ρ).w658876 = D.w658876 := by
    show N.w658876 = D.w658876
    rw [w762611, hDs.1, w376090]
    exact (congrArg w569116.w658876 (w428092 p)).trans (hE p).2.2.1
  have w393929 := ((e.normalForm ℂ g D hg (IsUnit.mk0 _ w387345) w675665 (w739702 hCe)).2.2 (N.map ρ) _ (w547519 w177481)
    w466751 (w270522 w815254) w003901 h1).1
  have hc := hDs.2 j (w : ℤ)
  rw [← w393929, w171211] at hc
  have w790301 := hB p
  rw [hc] at w790301
  have w107972 : (((μ s * Units.mk0 _ (w557112 p) * 1) ^ (w : ℤ) : ℂˣ) : ℂ) =
      ((μ s : ℂ) *
        (Matrix.of fun a b : Fin g => w978276.w536605 (C' s) (q a) (w076372 b)).det) ^ w := by
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast, Units.val_mul, Units.val_mul, Units.val_one,
      mul_one,
      Units.val_mk0]
  rw [← w107972]
  exact w790301

end w439130.w705092.w303889
