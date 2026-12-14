import P.M35730

noncomputable section

namespace w439130.w705092.w494574.v074912

open Set Filter Topology Metric
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)

namespace w206695

open w541206 (w569116 w032881 w589792)
open w742786 (w325526)
open w303889 (w527779 v066965)
open scoped LaurentSeries Matrix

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


theorem v779970 (w686387 : w325526) (w204204 : w527779) (w436837 : w541206.w857110) (w530436 : w032881)
    (w482950 : w589792) {g : ℕ} {C C' : w569116 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (w553929 : C.v225906) (hCe : C.v307400) (hiso : C.v463352 C' μ Φ) (w411446 : C'.v225906)
    (q w076372 : Fin g → ℕ) (G : Finset ℕ) (hq : v585129 C' = q) (hp : v585129 C = w076372) (w415612 : C.w658876 = G) :
    ∃ w557112 : (Matrix.of fun a b : Fin g => w536605 C' (q a) (w076372 b)).det ≠ 0,
      ∃ (E : w569116 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩), E.v225906 ∧ E.v307400 ∧ E.w658876 = G ∧
        C'.v463352 E (Units.mk0 _ w557112) Ψ ∧
        (∀ y n, (Ψ y).coeff n = ((Units.mk0 _ w557112 ^ n : ℂˣ) : ℂ) * y.coeff n) ∧
        (∀ k w, k ∈ G → E.c k w = 0) ∧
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
  obtain ⟨E, w761791, w960514, w890153, w822071, w967523, -, -, hex⟩ := (w482950 ℂ g w465394 w207760).2.2.2.2.1 (Units.mk0 _ w557112)
  have w581573 := w001678 w436837 w497056 w822071
  rw [one_mul] at w581573
  refine ⟨w557112, E, _, w960514, hex w977559, w890153.1.trans w473837, w581573, fun y n => w967523 y n,
    ?_, ?_, ?_, ?_⟩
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

theorem w688653 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) (k : ℕ)
    (hk : ∀ n < -(k : ℤ), y.coeff n = 0) :
    v080867 p y = ∑ l ∈ Finset.range (k + 1), y.coeff (-(l : ℤ)) * p l := by
  unfold v080867
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by rw [hk _ (by omega), zero_mul])

theorem w958785 {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ k : ℕ, ∀ n < -(k : ℤ), y.coeff n = 0 :=
  ⟨(-y.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem w319597 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (p : ℕ → R)
    (y : R⸨X⸩) : ρ (v080867 p y) = v080867 (ρ ∘ p) (y.map ρ) := by
  obtain ⟨k, hk⟩ := w958785 y
  rw [w688653 p y k hk, w688653 _ _ k (fun n hn => by simp [hk n hn]), map_sum]
  simp [map_mul]

theorem map_mul' {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem w321614 {d : ℂˣ} {Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (y : ℂ⸨X⸩)
    (hΨ : ∀ n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n) (p : ℕ → ℂ) :
    v080867 (fun l => (d : ℂ) ^ l * p l) (Ψ y) = v080867 p y := by
  unfold v080867
  refine finsum_congr fun l => ?_
  rw [hΨ, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_natCast]
  have h : (d : ℂ) ^ l ≠ 0 := pow_ne_zero _ d.ne_zero
  rw [show ((d : ℂ) ^ l)⁻¹ * y.coeff (-(l : ℤ)) * ((d : ℂ) ^ l * p l) =
    ((d : ℂ) ^ l)⁻¹ * (d : ℂ) ^ l * (y.coeff (-(l : ℤ)) * p l) by ring, inv_mul_cancel₀ h, one_mul]

theorem w977729 (hPL : w953830) {g : ℕ} {C C' E : w569116 ℂ g} {μ d : ℂˣ}
    {Φ Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (w411446 : C'.v225906) (w960514 : E.v225906) (hiso : C.v463352 C' μ Φ)
    (w581573 : C'.v463352 E d Ψ) (hΨ : ∀ y n, (Ψ y).coeff n = ((d ^ n : ℂˣ) : ℂ) * y.coeff n)
    (p p' : ℕ → ℂ) (hp' : w884527 C' p') (hrel : ∀ j, p j = v080867 p' (Φ (C.f j))) :
    ∃ q, w884527 E q ∧ (∀ j, p j = v080867 q ((Φ.trans Ψ) (C.f j))) ∧
      ∀ k, q k = v080867 (fun l => (d : ℂ) ^ l * p' l) (E.f k) := by
  have hL := ((hPL ℂ g C' w411446).2 p' hp').2.2.2.2.2 E d Ψ w960514 w581573
  obtain ⟨q, ⟨hq, w087664⟩, -⟩ := hL.1
  have w264725 := hL.2 q hq w087664
  refine ⟨q, hq, fun j => ?_, fun k => ?_⟩
  · rw [hrel j, AlgEquiv.trans_apply]
    apply w264725
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · have hk : E.f k ∈ E.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← w581573.2] at hk
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hk
    have w460931 : Ψ y = E.f k := hyk
    have h1 : q k = v080867 q (E.f k) := (((hPL ℂ g E w960514).2 q hq).2.1 k).symm
    rw [h1, ← w460931, ← w264725 y hy, w321614 y (hΨ y)]

theorem w206353 {P : Type} {g : ℕ} (S : Subalgebra ℂ (P → ℂ)) (C₀ : w569116 S g) (q : ℕ → S)
    (qp : P → ℕ → ℂ)
    (hp : ∀ x, w884527 (C₀.map ((Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom)) (qp x))
    (hq : ∀ x l, (q l : P → ℂ) x = qp x l) : w884527 C₀ q := by
  refine ⟨?_, fun l hl => ?_, fun a b => ?_⟩
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).1
  · apply Subtype.ext; funext x
    rw [hq]; exact (hp x).2.1 l hl
  · apply Subtype.ext; funext x
    have h := (hp x).2.2 a b
    set ρ := (Pi.evalRingHom (fun _ => ℂ) x).comp S.val.toRingHom with hρ
    have w192077 : (ρ ∘ q) = qp x := funext fun l => hq x l
    show (q a : P → ℂ) x * (q b : P → ℂ) x = ρ (v080867 q (C₀.f a * C₀.f b))
    rw [w319597, w192077, hq, hq, h, map_mul']
    rfl


theorem v044035 (e : w900437) : w956705 := by
  intro g n M M' μ r i j hg hr hdiff w887369 w000881
  have w686387 := e.blocks.w357698
  have w436837 := e.blocks.w700253
  have w204204 := e.w603025
  have hPL := e.points
  have w745398 : ∀ (l : ℕ) (w : ℤ),
      DifferentiableOn ℂ (fun s => (M' s).tow569116.c l w) (ball 0 r) :=
    fun l w => hdiff (Sum.inl (l, w))
  have w484556 : ∀ l : ℕ, DifferentiableOn ℂ (fun s => (M' s).val i l) (ball 0 r) :=
    fun l => hdiff (Sum.inr (i, l))
  have w591021 : ∀ s ∈ ball (0 : ℂ) r,
      (M' s).tow569116.w658876 = (M' 0).tow569116.w658876 ∧ (M' s).tow569116.v225906 :=
    fun s hs => ⟨(w887369 s hs).1, (w887369 s hs).2.1⟩
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhdsWithin_iff.1 w000881
  set ε := min ε₁ (r / 2) with w262948
  have hε : 0 < ε := lt_min hε₁ (by linarith)
  have w167635 : ∀ s : ℂ, s ∈ ball (0 : ℂ) ε → s ≠ 0 → (M s).w232148 (M 0).w658876 ∧
      ∃ Φ, (M s).v463352 (M' s) (μ s) Φ :=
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
  set G := (M 0).tow569116.w658876 with w281082
  set q := v585129 (M' 0).tow569116 with w072005
  set w076372 := v585129 (M 0).tow569116 with w960297
  have w580868 : ∀ b, 1 ≤ w076372 b := by
    obtain ⟨⟨⟨w573381, -, -, hg0⟩, -⟩, -⟩ := w167635 _ hs0.1 hs0.2
    intro b
    have hmem : v585129 (M ((ε / 2 : ℝ) : ℂ)).tow569116 b ∈ (M ((ε / 2 : ℝ) : ℂ)).tow569116.w658876 := by
      rw [(w313836 w204204 _ w573381).1]; simp
    rw [w481029 hg0] at hmem
    exact (w573381.range _ hmem).1
  have w346771 : ∀ s ∈ ball (0 : ℂ) r,
      v015178 (M' s).tow569116 (M 0).tow569116 =
        (Matrix.of fun a b : Fin g => w536605 (M' s).tow569116 (q a) (w076372 b)).det := by
    intro s hs
    rw [w414413 _ _ w580868, w481029 (w591021 s hs).1]
  have hcb : ∀ (l : ℕ) (w : ℤ), (fun p : w300491 ε => (M' p.1).tow569116.c l w) ∈ v832321 (w300491 ε) := by
    intro l w
    have hcont : ContinuousOn (fun s => (M' s).tow569116.c l w) (closedBall (0 : ℂ) (r / 2)) :=
      (w745398 l w).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (w426376 _ p.2.1)⟩
  have hvb : ∀ l : ℕ, (fun p : w300491 ε => (M' p.1).val i l) ∈ v832321 (w300491 ε) := by
    intro l
    have hcont : ContinuousOn (fun s => (M' s).val i l) (closedBall (0 : ℂ) (r / 2)) :=
      (w484556 l).continuousOn.mono (closedBall_subset_ball (by linarith))
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
    exact ⟨B, fun p => hB p.1 (w426376 _ p.2.1)⟩
  have hcf : ∀ (l : ℕ) (w : ℤ), (fun p : w300491 ε => ((M' p.1).tow569116.f l).coeff w) ∈ v832321 (w300491 ε) := by
    intro l w
    have : (fun p : w300491 ε => ((M' p.1).tow569116.f l).coeff w) =
        fun p => (M' p.1).tow569116.c l (w + l) := by
      funext p; simp [w569116.c]
    rw [this]
    exact hcb _ _
  have w808783 : ∀ (q' l : ℕ), (fun p : w300491 ε => w536605 (M' p.1).tow569116 q' l) ∈ v832321 (w300491 ε) :=
    fun q' l => (v832321 _).sub_mem (w509576 _) (hcf _ _)
  have : Nonempty (w300491 ε) := ⟨⟨_, hs0⟩⟩
  have hP : ∀ p : w300491 ε,
      ∃ w557112 : (Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det ≠ 0,
      ∃ (E : w569116 ℂ g) (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (w827376 : ℕ → ℂ), E.v225906 ∧ E.v307400 ∧ E.w658876 = G ∧
        (M p.1).tow569116.v463352 E (μ p.1 * Units.mk0 _ w557112) Ψ ∧ (∀ k w, k ∈ G → E.c k w = 0) ∧
        (∀ k w, w < 0 → E.c k w = 0) ∧ (∀ k, k ∉ G → E.c k 0 = 1) ∧
        (∀ k (m : ℕ), k ∉ G → E.c k ((m + 1 : ℕ) : ℤ) =
          (Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det ^ (m + 1) *
            (M' p.1).tow569116.c k ((m + 1 : ℕ) : ℤ) -
          (Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det ^ m *
            ∑ b, ((Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).adjugate *ᵥ
              fun a => w536605 (M' p.1).tow569116 (q a) k) b *
                ((M' p.1).tow569116.f (w076372 b)).coeff (((m + 1 : ℕ) : ℤ) - k)) ∧
        w884527 E w827376 ∧ (∀ j, (M p.1).val i j = v080867 w827376 (Ψ ((M p.1).tow569116.f j))) ∧
        ∀ k, w827376 k = v080867 (fun l =>
          ((Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det) ^ l *
          (M' p.1).val i l) (E.f k) := fun p => by
    obtain ⟨⟨⟨w553929, hCe, -, w376090⟩, -⟩, Φ, hΦ⟩ := w167635 p.1 p.2.1 p.2.2
    have hM' := w887369 p.1 (w714305 _ p.2.1)
    obtain ⟨w557112, E, w306442, w960514, w748464, w109029, w752827, w346719, h1, h2, h3, h4⟩ :=
      v779970 w686387 w204204 w436837 e.blocks.w793905 e.blocks.w814691 w553929 hCe hΦ.1 hM'.2.1 q w076372 G
        (w481029 hM'.1) (w481029 w376090) w376090
    obtain ⟨w827376, hqv, hrel, w365541⟩ := w977729 hPL hM'.2.1 w960514 hΦ.1 w752827 w346719 _ _
      (hM'.2.2 i) (fun j => hΦ.2 i j)
    exact ⟨w557112, E, Φ.trans w306442, w827376, w960514, w748464, w109029, w001678 w436837 hΦ.1 w752827, h1, h2, h3, h4, hqv,
      hrel, w365541⟩
  choose w557112 E Ψ w827376 hE using hP
  have w841431 : ∀ a b, (fun p : w300491 ε =>
      (Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)) a b) ∈ v832321 (w300491 ε) :=
    fun a b => w808783 _ _
  have hdm := w955470 _ w841431
  have w602840 : ∀ k (w : ℤ), (fun p => (E p).c k w) ∈ v832321 (w300491 ε) := by
    intro k w
    by_cases hk : k ∈ G
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.1 k w hk
      rw [this]; exact w509576 0
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have : (fun p => (E p).c k w) = fun _ => 0 := funext fun p => (hE p).2.2.2.2.2.1 k w hw
      rw [this]; exact w509576 0
    · have : (fun p => (E p).c k 0) = fun _ => 1 := funext fun p => (hE p).2.2.2.2.2.2.1 k hk
      rw [this]; exact w509576 1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, w = ((m + 1 : ℕ) : ℤ) := ⟨w.toNat - 1, by omega⟩
      have := funext fun p => (hE p).2.2.2.2.2.2.2.1 k m hk
      rw [this]
      refine (v832321 _).sub_mem ((v832321 _).mul_mem ((v832321 _).pow_mem hdm _) (hcb _ _))
        ((v832321 _).mul_mem ((v832321 _).pow_mem hdm _) (w003254 _ _ fun b _ =>
          (v832321 _).mul_mem ?_ (hcf _ _)))
      simp only [Matrix.mulVec, dotProduct]
      exact w003254 _ _ fun a _ => (v832321 _).mul_mem (w471619 _ w841431 _ _) (w808783 _ _)
  have w669221 : ∀ k, (fun p : w300491 ε => ∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
      ((Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det ^ l *
        (M' p.1).val i l)) ∈ v832321 (w300491 ε) :=
    fun k => w003254 _ _ fun l _ =>
      (v832321 _).mul_mem (w602840 _ _) ((v832321 _).mul_mem ((v832321 _).pow_mem hdm _) (hvb l))
  let w735801 : ℕ → v832321 (w300491 ε) := fun k => ⟨_, w669221 k⟩
  have w255358 : ∀ p k, (w735801 k : w300491 ε → ℂ) p = w827376 p k := by
    intro p k
    rw [(hE p).2.2.2.2.2.2.2.2.2.2 k, w688653 _ _ k]
    · show (∑ l ∈ Finset.range (k + 1), (E p).c k (-(l : ℤ) + k) *
          ((Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det ^ l *
            (M' p.1).val i l)) = _
      simp only [w569116.c, add_sub_cancel_right]
    · intro m hm
      have := (hE p).2.1 k (m + k) (by omega)
      simpa [w569116.c] using this
  obtain ⟨C₀, w841912, w428092⟩ := e.blocks.family g (w300491 ε) (v832321 _) G E
    (fun p => ⟨(hE p).1, (hE p).2.2.1⟩) w602840
  have w171211 : ∀ (D : w569116 (v832321 (w300491 ε)) g) p k w,
      (D.map ((Pi.evalRingHom (fun _ => ℂ) p).comp (v832321 _).val.toRingHom)).c k w =
        (D.c k w : w300491 ε → ℂ) p := fun _ _ _ _ => rfl
  have w838573 : C₀.v307400 := fun k w hw => by
    apply Subtype.ext
    funext p
    have := (hE p).2.1 k w hw
    rw [← w428092 p, w171211] at this
    simpa using this
  have w387345 : (small g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have w026332 : IsUnit (small g : v832321 (w300491 ε)) := by
    rw [← map_natCast (algebraMap ℂ (v832321 (w300491 ε)))]
    exact (IsUnit.mk0 _ w387345).map _
  have w371262 : w884527 C₀ w735801 := w206353 _ C₀ w735801 w827376
    (fun p => by rw [w428092 p]; exact (hE p).2.2.2.2.2.2.2.2.1) w255358
  obtain ⟨-, ⟨b, N, ⟨⟨-, w606045, w762611, w294089, w569628, -⟩, w815254, -⟩, -⟩, -⟩ :=
    e.blocks.normalForm (v832321 (w300491 ε)) g C₀ hg w026332 w841912 w838573
  obtain ⟨w069785, ⟨w237598, w277601⟩, -⟩ := (((hPL _ g C₀ w841912).2 w735801 w371262).2.2.2.2.2 N 1 w294089 w606045 w569628).1
  set z : v832321 (w300491 ε) := ∑ l ∈ Finset.range (j + 1), (N.f j).coeff (-(l : ℤ)) * w069785 l with hz
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖(z : w300491 ε → ℂ) p‖ ≤ B := z.2
  refine ⟨B, ?_⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, subset_rfl⟩] with s hs
  obtain ⟨hs, w936455⟩ := hs
  have hs0 : s ≠ 0 := w936455
  set p : w300491 ε := ⟨s, hs, hs0⟩ with w218842
  set ρ := (Pi.evalRingHom (fun _ => ℂ) p).comp (v832321 (w300491 ε)).val.toRingHom with hρ
  obtain ⟨Φ', w312562, w700779⟩ := (((w436837 (v832321 (w300491 ε))).2 1).2 w294089 w569628.1).2.2.1 ℂ ρ
  have hI := ((e.blocks.w814691 _ g C₀ w841912).2.2.2.2.2.1 ℂ ρ).2.2.2.2 N 1 w294089 Φ' w606045 w569628
    w312562 w700779
  rw [map_one, w428092 p] at hI
  obtain ⟨w466751, -, w270522, -, -⟩ := (e.blocks.w814691 _ g N w606045).2.2.2.2.2.1 ℂ ρ
  obtain ⟨⟨⟨w553929, hCe, w177481, w376090⟩, -⟩, -⟩ := w167635 s hs hs0
  have w960514 : (E p).v225906 := (hE p).1
  have w952469 : (M s).tow569116.v463352 (E p) (μ s * Units.mk0 _ (w557112 p)) (Ψ p) := (hE p).2.2.2.1
  have w214820 : w884527 (E p) (w827376 p) := (hE p).2.2.2.2.2.2.2.2.1
  have w281509 : ∀ j, (M s).val i j = v080867 (w827376 p) (Ψ p ((M s).tow569116.f j)) :=
    (hE p).2.2.2.2.2.2.2.2.2.1
  obtain ⟨w705979, w598855⟩ := ((hPL _ g N w606045).2 w069785 w237598).2.2.2.2.1 ℂ ρ
  have w912812 : ∀ k, w827376 p k = v080867 (ρ ∘ w069785) (Φ' ((E p).f k)) := by
    intro k
    have h1 : w827376 p k = ρ (w735801 k) := (w255358 p k).symm
    rw [h1, w277601 k, ← w598855, ← w700779, ← w428092 p]
    rfl
  have w264725 := (((hPL ℂ g (E p) w960514).2 (w827376 p) w214820).2.2.2.2.2 (N.map ρ) 1 Φ' w466751 hI).2
    (ρ ∘ w069785) w705979 w912812
  have w107972 : (M s).val i j = v080867 (ρ ∘ w069785) (Φ' (Ψ p ((M s).tow569116.f j))) := by
    rw [w281509 j]
    apply w264725
    rw [← w952469.2]
    exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  have hchain := w001678 w436837 w952469 hI
  obtain ⟨D, w921237, w675665, hDs, w793388, w058356, -, w547519, w739702⟩ :=
    (e.blocks.w814691 ℂ g (M s).tow569116 w553929).2.2.2.2.1 (μ s * Units.mk0 _ (w557112 p) * 1)
  have h1 := w001678 w436837 (w485366 w436837 w793388) hchain
  rw [inv_mul_cancel] at h1
  have w003901 : (N.map ρ).w658876 = D.w658876 := by
    show N.w658876 = D.w658876
    rw [w762611, hDs.1, w376090]
    exact (congrArg w569116.w658876 (w428092 p)).trans (hE p).2.2.1
  have w393929 := ((e.blocks.normalForm ℂ g D hg (IsUnit.mk0 _ w387345) w675665 (w739702 hCe)).2.2 (N.map ρ) _
    (w547519 w177481) w466751 (w270522 w815254) w003901 h1)
  have w076390 : ∀ y, Φ' (Ψ p y) = w921237 y := by
    intro y
    have := congrArg (fun F : LaurentSeries ℂ ≃ₐ[ℂ] LaurentSeries ℂ => F (w921237 y)) w393929.2
    simpa using this
  rw [w076390] at w107972
  set lam := μ s * Units.mk0 _ (w557112 p) * 1 with w605702
  have hfin : (lam : ℂ) ^ j * (M s).val i j = ρ z := by
    rw [w107972, w688653 _ _ j]
    · rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc : ρ ((N.f j).coeff (-(l : ℤ))) = (D.f j).coeff (-(l : ℤ)) := by
        rw [← w393929.1]; rfl
      have w373123 : (D.f j).coeff (-(l : ℤ)) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) * ((M s).tow569116.f j).coeff (-(l : ℤ)) := by
        have := hDs.2 j (-(l : ℤ) + j)
        simp only [w569116.c, add_sub_cancel_right] at this
        exact this
      have hu : (lam : ℂ) ^ j * ((lam ^ (-(l : ℤ)) : ℂˣ) : ℂ) =
          ((lam ^ (-(l : ℤ) + j) : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]
      rw [map_mul, hc, w373123, w058356, ← mul_assoc, ← mul_assoc, hu]
      rfl
    · intro m hm
      rw [w058356]
      have := hCe j (m + j) (by omega)
      simp only [w569116.c, add_sub_cancel_right] at this
      rw [this, mul_zero]
  have hlv : ((lam : ℂˣ) : ℂ) =
      μ s * (Matrix.of fun a b : Fin g => w536605 (M' s).tow569116 (q a) (w076372 b)).det := by
    have h : ((lam : ℂˣ) : ℂ) =
        μ s * (Matrix.of fun a b : Fin g => w536605 (M' p.1).tow569116 (q a) (w076372 b)).det := by
      rw [w605702, Units.val_mul, Units.val_mul, Units.val_one, mul_one, Units.val_mk0]
    exact h
  rw [w346771 s (w714305 s hs), ← hlv, hfin]
  exact hB p

end w206695

theorem w206695 : w732682 := by
  exact w206695.v044035

end w439130.w705092.w494574.v074912
