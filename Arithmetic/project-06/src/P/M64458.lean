module
public import P.M81242
public import P.M28704

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)

namespace w856814

variable {K : Type} [Field K]

section Simple

variable {R : Type} [CommRing R] [Algebra R K]

def v324270 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom

theorem w314606 {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (v324270 y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v324270]
  | add p q hp hq => simp_all [v324270]
  | mul_X p n hp => cases n <;> simp_all [v324270]

theorem w876529 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    v324270 y (pderiv none P) = (v324270 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v324270]
  | add p q hp hq => simp_all [v324270]
  | mul_X p n hp => cases n <;> simp_all [v324270, Derivation.leibniz] <;> ring

theorem w061442 [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := v324270 y P with hq
  have w190203 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have w432456 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, w314606]; exact hPx
  set m := q.rootMultiplicity x with w358442
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos w190203).mpr w432456
  have w713276 : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [w358442, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x w190203)
  have w575453 : m ≤ P.totalDegree := by
    have w795580 : m ≤ q.natDegree := by
      by_contra h
      exact w713276 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine w795580.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have w453135 : ∀ k, v324270 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w876529, ih]
  refine ⟨m, hm, w575453, ?_, ?_⟩
  · rw [← w314606, w453135]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← w314606, w453135]
    exact w713276

theorem w921950 {F : Type} [Field F] (z : v294081 K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have w107972 : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [v294081.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, w107972, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (w107972 (w' i)).symm)

end Simple

variable [CharZero K]

theorem w896019 {ι : Type} {v : ι → K} (w573381 : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp w573381

theorem w326537 (w241891 : w866641) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, w500833, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, w432260⟩ := w241891 K ⊥ s _ (w896019 (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, w500833 ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := w432260 (e ⟨y b, w500833 ⟨b, rfl⟩⟩) (e ⟨y c, w500833 ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, w500833 ⟨b, rfl⟩⟩ ≠ e ⟨y c, w500833 ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]

theorem v728609 {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h

theorem w936188 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]


theorem w041121 {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra w592256
  have w627888 : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, w592256⟩
  have := hmax _ w627888
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem w666759 {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w243146 (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num

theorem w920146 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : v721114 X b P) :
    v721114 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem w876886 {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : v721114 X (size n) P) (hk : k ≤ size n) : v721114 X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [w243146]
  set b := size n
  have w453135 : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ w526300 ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(w439130.w966260.w930355.w161731.w585398 _ i).trans ih.1,
        (w439130.w966260.w930355.w161731.w312832 _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have w817308 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have w917417 : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have w604278 : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have w209487 : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(w453135 k).1.trans (by omega), (w453135 k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left w817308 k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) w604278

end w856814

open w856814 in
theorem w523646 : w856814 := by
  intro w241891 w406222 w064394 F _ _ 𝒢 β _ y
  classical
  have hrep := (w064394 F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun w745081 => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := w326537 w241891 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra w578199
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := w041121 y w578199
    set w660904 : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) w660904
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) w660904)
      rw [AlgebraicIndependent.option_iff_transcendental (x := w660904) hS (y i₀), Transcendental, not_not]
      have hr : Set.range w660904 = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := w061442 w660904 (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have w293485 : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (w745081.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := w936188 (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact w293485 hcomp
  · intro a X L f w743911 hy hyR hfR w225853
    obtain ⟨hsa, w073567, hX, hH⟩ := w743911
    have hcard : Fintype.card β ≤ 𝒢.s := v728609 𝒢.basis hy
    have w104130 : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have w970408 : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra w592256
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr w592256
      obtain ⟨d, hd⟩ := w326537 w241891 𝒢.basis hind none
      have h1 := hd none
      have h0 := w225853 d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (w406222 a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa w073567 hX w104130
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, w424745, hQ, hQ'⟩ := w061442 y hinj hP0 hPz
    have hb : m ≤ size (L + w353121 a 1) := w424745.trans hPs.1
    have w808078 := w876886 none hX hPs (k := m - 1) (by omega)
    have w387345 := w876886 none hX hPs hb
    have hc : 2 * w353121 a 1 + 3 ≤ w353121 a 2 := by
      have h1 : 1000 ≤ w353121 a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : w353121 a 2 = w353121 a 1 * w353121 a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * w353121 a 1 ≤ w353121 a 1 * w353121 a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : w353121 a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, w920146 (by omega) (w666759 (by omega)) w808078, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + w353121 a 1 + 2
    have hw : ∀ o, 𝒢.w799124 X L₂ (w o) := by
      rintro (_ | b)
      · exact (w064394 F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (w064394 F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have w073579 : 𝒢.w799124 X (L₂ + w353121 a 1) (aeval w ((pderiv none)^[m] P)) :=
      (w064394 F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX w970408 hw w387345
    have w528665 : 𝒢.w131981 a X (L₂ + w353121 a 1) 0 :=
      ⟨hsa, by omega, hX, fun H w152520 hHs => hH H w152520 (w920146 (by omega) (w666759 (by omega)) hHs)⟩
    have w573381 := ((w064394 F 𝒢 a X (L₂ + w353121 a 1)).2.2.2.2.1 _ w528665 w073579).1 hQ'
    rw [w921950 𝒢.z w fun o => (hw o).1] at w573381
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact w573381

end w439130.V.w121505
