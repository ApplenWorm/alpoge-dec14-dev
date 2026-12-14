module
public import P.M31991

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w338746
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : w267866) (g : ℕ)

def w336906 : Subring (MvPolynomial (Fin g) w687479) where
  carrier := {P | ∀ d, s.v (P.coeff d) ≤ 1}
  mul_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by
      rw [map_mul]; exact mul_le_one' (hP _) (hP' _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_add]; exact Valuation.map_add_le _ (hP d) (hP' d)
  zero_mem' d := by simp
  neg_mem' {P} hP d := by simpa using hP d

def w807675 : Subring (MvPolynomial (Fin g) w687479)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ w336906 s g}
  mul_mem' {N N'} hN hN' k := by
    rw [coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hN _) (hN' _)
  one_mem' k := by
    rw [coeff_one]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  add_mem' {N N'} hN hN' k := by
    rw [coeff_add]; exact Subring.add_mem _ (hN k) (hN' k)
  zero_mem' k := by simpa using Subring.zero_mem _
  neg_mem' {N} hN k := by simpa using Subring.neg_mem _ (hN k)

variable {s g}

theorem w967703 {P : MvPolynomial (Fin g) w687479} (hP : P ∈ w336906 s g) : C P ∈ w807675 s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem w829148 : (X : (MvPolynomial (Fin g) w687479)[X]) ∈ w807675 s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem w970952 {N : (MvPolynomial (Fin g) w687479)[X]} (hN : N ∈ w807675 s g) :
    derivative N ∈ w807675 s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def w236306 {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨w860464, h2', w977972⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 w860464
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 w977972
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨w860464, h2', w977972⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 w860464, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 w977972
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem w062050 {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ w236306 w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem w276146 (s : w267866) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : w687479 →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → w687479) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (w178899 : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : w687479) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (w629826 : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) w687479)[X]} (hN : N ∈ w807675 s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) w687479 →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ w236306 w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((w062050 w ρ).2 ⟨hz, by simpa [hι] using he, w629826⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (w062050 w ρ).2 ⟨hX i, by simpa [hι] using ht i, w178899 i⟩)
    exact (w062050 w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
  have h1 : (N.eval₂ Φ (z, ι e)).1 = N.eval₂ (MvPolynomial.eval₂Hom ι X) z := by
    have hc : (RingHom.fst L L).comp Φ = MvPolynomial.eval₂Hom ι X :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.fst L L) (z, ι e)
    rw [hc] at this; simpa using this
  have h2 : (N.eval₂ Φ (z, ι e)).2 = ι ((N.map (MvPolynomial.eval t)).eval e) := by
    have hc : (RingHom.snd L L).comp Φ = ι.comp (MvPolynomial.eval t) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.snd L L) (z, ι e)
    rw [hc] at this
    rw [eval_map, Polynomial.hom_eval₂]; simpa using this
  obtain ⟨m1, w066881, w894543⟩ := (w062050 w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, w066881, w894543⟩

theorem w604226 {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
    (hc : ∀ i, w (p.coeff i) ≤ 1) {x : L} (hx : p.eval x = 0) : w x ≤ 1 := by
  by_contra h
  push_neg at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < w (x ^ p.natDegree) := by
    refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (p.coeff i) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = w x ^ i := one_mul _
      _ < w x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have := Valuation.map_add_eq_of_lt_left w hlt
  rw [← heval, hx, map_zero] at this
  exact pow_ne_zero _ ((w.ne_zero_iff).2 hx0) (by rw [map_pow] at this; exact this.symm)

section Clear
variable {s : w267866} {g : ℕ} {E : Type*} [Field E] [Algebra w687479 E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def w166025 (s : w267866) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) w687479,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem w125096 (w762077 : w166025 u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ w336906 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ w807675 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ w336906 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ w807675 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := w762077 _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (w967703 fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (w967703 (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ w829148 _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem w289411 (w762077 : w166025 u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ w336906 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ w807675 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := w125096 w762077 p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (w967703 hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, w854262⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (w967703 hD') hN, ?_⟩
      rw [Polynomial.map_mul, w854262, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem w468701 {F : Type*} [Field F] [Algebra w687479 F] {g : ℕ} (T : Fin g → F) :
    adjoin w687479 (Set.range fun i => (⟨T i, subset_adjoin w687479 _ ⟨i, rfl⟩⟩ : adjoin w687479 (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin w687479 (Set.range T) ≤ (adjoin w687479 (Set.range fun i =>
      (⟨T i, subset_adjoin w687479 _ ⟨i, rfl⟩⟩ : adjoin w687479 (Set.range T)))).map (adjoin w687479 (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin w687479 _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, w978027⟩ := hle x.2
  rwa [show m = x from Subtype.ext w978027] at hm

set_option maxHeartbeats 1000000 in
theorem w833382 (hP : w000907) (hR : w114228) : w539814 := by
  intro _ w601425 hGE w095606 w282145 w203611 hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin w687479 (Set.range T) with hK
  set w740717 : Fin g → K := fun i => ⟨T i, subset_adjoin w687479 _ ⟨i, rfl⟩⟩ with w467578
  have w829922 : adjoin w687479 (Set.range w740717) = ⊤ := w468701 T
  have w697517 : ∀ P : MvPolynomial (Fin g) w687479, algebraMap K F (MvPolynomial.aeval w740717 P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := w687479) w740717) := by
    have h' : AlgebraicIndependent w687479 (IsScalarTower.toAlgHom w687479 K F ∘ w740717) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have w121830 : w549286 s.v u w740717 := fun P => by
    rw [hu, Valuation.comap_apply, w697517]; exact hch.w290733 P
  obtain ⟨w004087, w762077⟩ := w282145 w687479 K g w740717 s s.v u (w095606 s).1 w829922 w121830
  obtain ⟨-, hrep⟩ := w203611 K F s v y w004087 hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with w000707
  have w806547 : q ∈ Ps := Finset.mem_insert_self _ _
  have w341792 : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have w184992 : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, w575570, hN⟩ := w289411 (s := s) w762077 Ps hPs
  choose! N w697278 w236949 using hN
  set d := MvPolynomial.aeval w740717 D with hd
  have w675665 : v (algebraMap K F d) = 1 := w575570
  have w778152 : ∀ M : (MvPolynomial (Fin g) w687479)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval w740717).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval w740717).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => w697517 P]
  set Q := N q with w880091
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with w281082
  have w458528 : Q.map (MvPolynomial.aeval w740717).toRingHom = C d * q := w236949 q w806547
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff w458528
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval w740717).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := w604226 v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have w330732 : G ∈ w807675 s g := Subring.mul_mem _ (Subring.mul_mem _
    (w970952 (w697278 q w806547)) (Subring.prod_mem _ fun r hr => w697278 _ (w184992 r hr)))
    (w967703 hD)
  have w307765 : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [w778152, w458528, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have w568699 : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← w697517]; exact w675665
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval w740717).toRingHom)) = 1 := fun r hr => by
    rw [w236949 _ (w184992 r hr), map_mul, aeval_C, map_mul, w675665, one_mul]; exact (hab r hr).2.1
  have w690464 : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [w778152]
    have e1 : G.map (MvPolynomial.aeval w740717).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval w740717).toRingHom) * C d := by
      rw [w281082, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, w458528,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, w675665,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact w675665)
  obtain ⟨t, η, ht, hη, w717004, w378312, w112793⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => w697278 q w806547 k d) (fun k d => w330732 k d) w307765 w568699 w690464
  rw [hlc] at w378312
  set w418446 : Fin g → K := fun i => (w740717 i - algebraMap w687479 K (t i)) / algebraMap w687479 K c with w277491
  have w982931 : algebraMap w687479 K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have w861243 : ∀ i, w740717 i = algebraMap w687479 K c * w418446 i + algebraMap w687479 K (t i) := fun i => by
    simp only [w277491]; rw [mul_comm, div_mul_cancel₀ _ w982931, sub_add_cancel]
  have w147397 : adjoin w687479 (Set.range w418446) = ⊤ := by
    rw [eq_top_iff, ← w829922, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [w861243 i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have w208384 : AlgebraicIndependent w687479 w418446 := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) w687479 →ₐ[w687479] MvPolynomial (Fin g) w687479 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) w687479 →ₐ[w687479] MvPolynomial (Fin g) w687479 :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have w850144 : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id w687479 _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval w418446 = (MvPolynomial.aeval w740717).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, w277491, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective w850144)
  obtain ⟨w579066, hw0⟩ := hGE w687479 K g w418446 s.v w208384 w147397
  obtain ⟨w333442, -⟩ := w282145 w687479 K g w418446 s s.v w579066 (w095606 s).1 w147397 hw0
  have w494997 : w012146 w579066 w418446 := hEF.2 K s w579066 g w418446 w147397 hw0
  obtain ⟨w, hw⟩ := w601425 K (AlgebraicClosure K) w579066
  set ι : w687479 →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap w687479 K) with w517149
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [w517149, RingHom.comp_apply, hw, w333442.const]
  set w840301 : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (w740717 i) with w280819
  have w330347 : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval w740717).toRingHom =
      MvPolynomial.eval₂Hom ι w840301 :=
    MvPolynomial.ringHom_ext (fun x => by simp [w517149]) (fun i => by simp [w280819])
  have w430777 : ∀ i, w (w840301 i) ≤ 1 ∧ w (w840301 i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (w840301 i - ι (t i)) ≤ s.v c := by
      have e : w840301 i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap w687479 K c * w418446 i) := by
        show algebraMap K _ (w740717 i) - algebraMap K _ (algebraMap w687479 K (t i)) = _
        rw [← map_sub, w861243 i, add_sub_cancel_right]
      rw [e, hw, map_mul, w333442.const]
      calc s.v c * w579066 (w418446 i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (w494997.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : w840301 i = (w840301 i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) w687479)[X]}, M ∈ w807675 s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι w840301) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι w840301) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz w629826 => w276146 s w (s.v c) ι hι w840301 t (fun i => (w430777 i).1) ht (fun i => (w430777 i).2) z η hz
      hη w629826 hM
  have w794970 : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have w979939 := fun {M : (MvPolynomial (Fin g) w687479)[X]} (hM : M ∈ w807675 s g) =>
    hcong hM (ι η) w794970 (by simp)
  have w188591 : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι w840301) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← w330347, ← Polynomial.map_map, w236949 p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have w629336 : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι w840301) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← w330347, ← Polynomial.map_map, w458528, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have w208071 : MvPolynomial.eval₂Hom ι w840301 D = algebraMap K (AlgebraicClosure K) d := by rw [← w330347]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have w517190 : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← w112793, w281082, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have w728137 : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (w979939 (w697278 _ (w184992 r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (w979939 (w970952 (w697278 q w806547))).2.1 w728137)
    w378312.le w517190
  obtain ⟨w898874, hP1⟩ := hunit _ _ (w979939 (w970952 (w697278 q w806547))).2.1 w728137 h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (w979939 (w697278 _ (w184992 r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (w979939 (w697278 _ (w184992 r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have w718289 : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (w979939 (w967703 hD)).2.2
    rw [eval₂_C, map_C, eval_C, w208071] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, w378312]; exact hc1))
    rwa [hι, w378312] at this
  have w266354 : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (w979939 (w697278 q w806547)).2.2
    rw [w188591 q w806547, w717004, map_zero, sub_zero, map_mul, w718289, one_mul] at h
    exact h
  have w589476 : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (w979939 (w970952 (w697278 q w806547))).2.2
    rw [w629336] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, w898874]; exact hc1))
    rwa [map_mul, w718289, one_mul, hι, w898874] at this
  have w901978 : ∀ i, w579066 (q.coeff i) ≤ 1 := fun i => by
    have h1 := (w979939 (w967703 (w697278 q w806547 i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι w840301 (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) w458528
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← w330347]; rfl
    rwa [e, map_mul, w718289, one_mul, hw] at h1
  obtain ⟨z, w339743, w076573, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact w901978 i) w794970 w266354 hc1 w589476
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ w794970 (w076573.trans hc1.le)
  have w629826 : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact w076573
  have w556544 : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact w339743⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, w556544⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with w121837
  have w162481 : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, w556544⟩
    rw [← e] at this
    exact this
  have w285175 : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have w985744 : ∀ x : w687479, φ (algebraMap w687479 F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply w687479 K F, w285175]; rfl
  have w303809 : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, w162481, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have w782867 : ∀ x, v' x = w (φ x) := fun x => rfl
  have w034140 : v'.comap (algebraMap K F) = w579066 := Valuation.ext fun x => by
    rw [Valuation.comap_apply, w782867, w285175, hw]
  have w468319 : w940079 K v' y := ⟨hy.1, hy.2.1, fun i => by rw [w782867, w285175, hw]; exact w901978 i, by
    rw [w782867, w303809, ← derivative_map]; exact hz'⟩
  have w152676 : w399005 s (v'.comap (algebraMap K F)) := w034140 ▸ w333442
  obtain ⟨w051738, -⟩ := w203611 K F s v' y w152676 w468319
  have hframe := hEF.1 K F s v' y g w418446 w152676 w468319 (w034140 ▸ w494997)
  refine ⟨v', t, w051738, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, w277491, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, w727946⟩ := hab r hr
    obtain ⟨w350689, w158765, w773225⟩ := hcong (w697278 _ (w341792 r hr)) z hzw w629826
    obtain ⟨hb1, -, w924906⟩ := hcong (w697278 _ (w184992 r hr)) z hzw w629826
    rw [w188591 _ (w341792 r hr)] at w350689 w773225
    rw [w188591 _ (w184992 r hr)] at w924906
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with w499597
    have hβ : s.v β = 1 := hbt r hr
    set w912665 := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with w686179
    set w725258 := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with w148147
    have w534558 : w w725258 = 1 := by
      have := Valuation.map_eq_of_sub_lt w (w924906.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * w725258 = w912665 := by
      have h := congrArg φ w727946
      rw [map_mul, w303809, w303809] at h
      rw [w686179, w148147, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, w534558, mul_one] at h
      rw [h]; exact w350689
    have w814361 : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact w158765, ?_⟩
    rw [w782867, map_sub, w985744, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - w725258) + (w912665 - ι α)) / ι β := by
      rw [eq_div_iff w814361, sub_mul, div_mul_cancel₀ _ w814361]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ w773225
    rw [map_mul]
    calc w (φ r) * w (ι β - w725258) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact w924906)
      _ = s.v c := one_mul _

end w439130.w611278.Dual.w338746
