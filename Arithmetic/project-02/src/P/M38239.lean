import P.M30599
import P.M61021
import P.M81413

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w373438 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem w688653 (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    v080867 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold v080867
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem w505549 (p : ℕ → R) : v080867 p 0 = 0 := by
  simp [v080867]

private theorem w127389 (p : ℕ → R) (y z : R⸨X⸩) : v080867 p (y + z) = v080867 p y + v080867 p z := by
  obtain ⟨M, hM⟩ := w373438 y
  obtain ⟨N, hN⟩ := w373438 z
  rw [w688653 p y (N := M + N) fun l hl => hM l (by omega),
    w688653 p z (N := M + N) fun l hl => hN l (by omega),
    w688653 p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem w541129 (p : ℕ → R) (a : R) (y : R⸨X⸩) : v080867 p (a • y) = a * v080867 p y := by
  obtain ⟨N, hN⟩ := w373438 y
  rw [w688653 p y hN, w688653 p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def w175808 (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := v080867 p
  map_add' := w127389 p
  map_smul' := w541129 p

private theorem w973746 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R} (hp : ∀ j ∈ C.w658876, p j = 0) (j : ℕ) :
    v080867 p (C.f j) = p j := by
  by_cases hj : j ∈ C.w658876
  · rw [hC.zero j hj, hp j hj, w505549]
  · unfold v080867
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.w730648 j hj j hj]
      simp
    · by_cases hlg : l ∈ C.w658876
      · rw [hp l hlg, mul_zero]
      · rw [hC.w730648 j hj l hlg]
        simp [hl]

private theorem w715960 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R} (hp : w884527 C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    v080867 p (y * z) = v080867 p y * v080867 p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, w973746 hC hp.2.1, w973746 hC hp.2.1]
    | zero => rw [mul_zero, w505549, mul_zero]
    | add u v _ _ hu w573381 => rw [mul_add, w127389, w127389, hu, w573381, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, w541129,
        HahnSeries.C_mul_eq_smul, w541129, hu, mul_left_comm]
  | zero => rw [zero_mul, w505549, zero_mul]
  | add u v _ _ hu w573381 => rw [add_mul, w127389, w127389, hu, w573381, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, w541129, HahnSeries.C_mul_eq_smul,
      w541129, hu, mul_assoc]

private theorem v570845 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem w118507 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R} (hp : w884527 C p) (r : R) :
    v080867 p (algebraMap R R⸨X⸩ r) = r := by
  rw [v570845, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, w541129, ← hC.one, w973746 hC hp.2.1, hp.1, mul_one]

private def w765188 (C : w569116 R g) (hC : C.v225906) (p : ℕ → R) (hp : w884527 C p) : C.ring →ₐ[R] R where
  toFun y := v080867 p y.1
  map_one' := by
    show v080867 p (1 : R⸨X⸩) = 1
    rw [← hC.one, w973746 hC hp.2.1, hp.1]
  map_mul' y z := w715960 hC hp ((w882896.w769753 hC _).1 y.2)
    ((w882896.w769753 hC _).1 z.2)
  map_zero' := w505549 p
  map_add' y z := w127389 p y.1 z.1
  commutes' r := w118507 hC hp r

private theorem w918004 {C : w569116 R g} (hC : C.v225906) (χ : C.ring →ₐ[R] R) :
    ∃ p, w884527 C p ∧ ∀ y, χ y = v080867 p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = v080867 p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := w373438 y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((w882896.w761177 hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, v570845, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [w688653 p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem w530732 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R} (hp : w884527 C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : w371391 j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := w882896.w558704 (w882896.w887295 hC (j := 2 * g + 1) (by omega))
      (w882896.w887295 hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, w688653 p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem w952841 {C : w569116 R g} (hC : C.v225906) {p p' : ℕ → R} (hp : w884527 C p)
    (hp' : w884527 C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [w530732 hC hp hj, w530732 hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem w029229 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R} (hp : w884527 C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [w569116.c] using hc i (n + i)
  have w728137 : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [w530732 hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (w728137 _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem w319597 {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    v080867 (ρ ∘ p) (y.map ρ) = ρ (v080867 p y) := by
  obtain ⟨N, hN⟩ := w373438 y
  rw [w688653 p y hN, w688653 (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem w895456 {C : w569116 R g} {p : ℕ → R} (hp : w884527 C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : w884527 (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← w319597]
    congr 1
    exact map_mul (BaseChange.v938832 ρ) (C.f a) (C.f b)

private theorem w087548 {C C' : w569116 R g} (hC : C.v225906) (hC' : C'.v225906)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : w884527 C p)
    (hp' : w884527 C' p') (h : ∀ j, p j = v080867 p' (Φ (C.f j))) : ∀ y ∈ C.ring, v080867 p y = v080867 p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have w477261 : ∀ {D : w569116 R g}, D.v225906 → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (w882896.w769753 hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [w973746 hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, w118507 hC hp, w118507 hC' hp']
  | add x z _ _ hx hz => rw [map_add, w127389, w127389, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, w715960 hC hp (w477261 hC x hx') (w477261 hC z hz'),
      w715960 hC' hp' (w477261 hC' _ (hmem x hx')) (w477261 hC' _ (hmem z hz')), hx, hz]

private theorem w718152 {C C' : w569116 R g} (hC : C.v225906) (hC' : C'.v225906) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.v463352 C' μ Φ) {p : ℕ → R} (hp : w884527 C p) :
    (∃! p', w884527 C' p' ∧ ∀ j, p j = v080867 p' (Φ (C.f j))) ∧
      ∀ p', w884527 C' p' → (∀ j, p j = v080867 p' (Φ (C.f j))) → ∀ y ∈ C.ring, v080867 p y = v080867 p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', w573381⟩ := w918004 hC' ((w765188 C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, v080867 p x = v080867 p' (Φ x) := fun x hx => by
    rw [← w573381 ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => w087548 hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), w973746 hC hp.2.1]
  · have w763468 := w087548 hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, w931535⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at w931535
    rw [← w973746 hC' hp''.2.1, ← w973746 hC' hp'.2.1, ← w931535, ← w763468 y hy, key y hy]

theorem w115174 : w822851 := by
  intro _ R _ g C hC
  exact ⟨w918004 hC, fun p hp => ⟨⟨w765188 C hC p hp, fun _ => rfl⟩, w973746 hC hp.2.1,
    fun _ hp' h => w952841 hC hp hp' h, fun S hc h => w029229 hC hp S hc h,
    fun _ _ ρ => ⟨w895456 hp ρ, fun y => w319597 ρ p y⟩,
    fun _ _ _ hC' hiso => w718152 hC hC' hiso hp⟩⟩

end w439130.w705092.w494574.w911996
