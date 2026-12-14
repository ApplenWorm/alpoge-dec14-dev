import P.M30599

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w494574.w911996
open w541206 v476208

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma w541129 (p : ℕ → R) (a : R) (y : R⸨X⸩) : v080867 p (a • y) = a * v080867 p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [v080867, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma w321614 {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    v080867 (fun j => (μ : R) ^ j * p j) (σ y) = v080867 p y := by
  simp only [v080867, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma w569116.w644832.v370822 {C C' : w569116 R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.w644832 μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [w569116.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma w858306 {C C' : w569116 R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.w644832 μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : w884527 C p) :
    w884527 C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [w569116.w644832.v370822 h hσ a, w569116.w644832.v370822 h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, w541129, w321614 hσ, ← hp.2.2 a b]
  ring

private lemma v296206.w190214 {M M' : v296206 R g n} {μ : Rˣ} :
    M.w644832 μ M' ↔ M.tow569116.w644832 μ M'.tow569116 ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [v296206.v493246, v185394.v668546] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, w573381⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [v296206.v493246, v185394.v668546] using w573381 i j

private lemma w569116.w644832.v633342 {C C' C'' : w569116 R g} {μ : Rˣ} (h' : C.w644832 μ C')
    (h'' : C.w644832 μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨w988809, w120835⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := w120835 j (k + j)
    simp only [w569116.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' w988809
  subst hf
  rw [hg', w988809]

private lemma v296206.w644832.v633342 {M M' M'' : v296206 R g n} {μ : Rˣ} (h' : M.w644832 μ M')
    (h'' : M.w644832 μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [v296206.w190214] at h' h''
  have hc : C' = C'' := w569116.w644832.v633342 h'.1 h''.1
  subst hc
  have w573381 : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst w573381
  rfl

private lemma w021255 (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma w130640 (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma v296206.w891540 (pl : w953830) (cells : v174840) {M : v296206 R g n} (hM : M.v225906) :
    M.v463352 M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.w930249.w700253 R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma v296206.w130503 (pl : w953830) (cells : v174840) {M : v296206 R g n} (hM : M.v225906) (μ : Rˣ) :
    ∃ M' Φ, M'.v225906 ∧ M.w644832 μ M' ∧ M.v463352 M' μ Φ ∧ ∀ S, M.w232148 S → M'.w232148 S := by
  obtain ⟨C', Φ, hC', w890153, hiso, hΦ, -, hN, hE⟩ := (cells.w930249.w814691 R g M.tow569116 hM.1).2.2.2.2.1 μ
  have w573381 : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : v296206 R g n).v225906 :=
    ⟨hC', fun i => w858306 w890153 hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, w573381, v296206.w190214.2 ⟨w890153, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, w890153.1.trans hS.1.2.2.2⟩, w573381⟩⟩
  change M.val i j = v080867 (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [w321614 hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma v296206.v463352.symm (pl : w953830) (cells : v174840) {M D : v296206 R g n} (hM : M.v225906)
    (hD : D.v225906) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.v463352 D μ Φ) : D.v463352 M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.w930249.w700253 R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.tow569116 μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma v296206.v463352.v668769 (pl : w953830) (cells : v174840) {M D : v296206 R g n} (hM : M.v225906)
    (hD : D.v225906) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.v463352 D μ Φ) (hg : M.v407544) : D.v407544 := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', w763155, hcomm⟩ := (((cells.w930249.w700253 R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have w752827 := ((cells.w930249.w814691 R g M.tow569116 hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.tow569116 μ Φ Φ'
      hD.1 h.1 w763155 hcomm
    have hic : IsIntegrallyClosed (M.tow569116.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.tow569116.map ρ).ring
    rw [← w752827.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.tow569116.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.tow569116 hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma v296206.v463352.w757149 (pl : w953830) {M D : v296206 R g n} (hM : M.v225906)
    (hD : D.v225906) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.v463352 D μ Φ) (hb : M.w839332) : D.w839332 := by
  obtain ⟨T, hT, w022437⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [w021255, ← map_pow]
    refine w130640 _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (w022437 j hj).1, rfl⟩
  · rw [w021255, ← map_pow, w541129,
      ← (((pl R g M.tow569116 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.tow569116 μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (w022437 j hj).1, (w022437 j hj).2 i, mul_zero]

private lemma v296206.v463352.trans (pl : w953830) (cells : v174840) {M D D' : v296206 R g n}
    (hD : D.v225906) (hD' : D'.v225906) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.v463352 D μ Φ) (h' : D.v463352 D' ν Ψ) :
    M.v463352 D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.w930249.w700253 R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.tow569116 ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma w825002 (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma v296206.w869807.v563462 (cells : v174840) {M M' D D' : v296206 R g n} (hM : M.v225906)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.w644832 μ M') (hD' : D.w644832 μ D')
    (hs : M.w869807 S b D) : ∃ b', M'.w869807 S b' D' := by
  obtain ⟨⟨⟨w055743, -, w868476, -⟩, hN, w083319⟩, w675665, Φ, ⟨hiso, w107972⟩, w044520⟩ := hs
  rw [v296206.w190214] at hM' hD'
  obtain ⟨C₁, w205792, -, hC₁, w184909, w140745, -, -, -⟩ := (cells.w930249.w814691 R g M.tow569116 hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, w239340, w360415, w731726, w406057, w469143, w620280, w393929, -⟩ :=
    (cells.w930249.w814691 R g D.tow569116 w675665.1).2.2.2.2.1 μ
  obtain rfl := w569116.w644832.v633342 hM'.1 hC₁
  obtain rfl := w569116.w644832.v633342 hD'.1 w731726
  have w947525 := cells.w930249.w700253 R
  have hsymm := ((w947525.2 μ).2 w205792 w184909.1).1
  have h1 := ((w947525.2 1).2 Φ hiso.1).2.1 μ w239340 w406057.1
  have h2 := ((w947525.2 μ⁻¹).2 w205792.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := w569116.w644832.v370822 hM'.1 w140745
  have w729648 : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have w641080 : M'.v688623 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • w205792 (M.v688623 b) := by
    simp only [w569116.v688623, hf, map_add, map_sum, w825002, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have w633072 : M'.ring.map (w205792.symm.trans (Φ.trans w239340) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← w406057.2, ← hiso.2, ← w184909.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have w306557 : (w205792.symm.trans (Φ.trans w239340)) (M'.v688623 fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [w641080, AlgEquiv.trans_apply, AlgEquiv.trans_apply, w825002, AlgEquiv.symm_apply_apply,
      w825002, w044520, w825002]
    ext k
    rw [HahnSeries.coeff_smul, w469143, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have w630283 : D'.v225906 := ⟨w360415, fun i => by rw [w729648 i]; exact w858306 hD'.1 w469143 (w675665.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, w360415, by rw [hD'.1.1, w868476], w205792.symm.trans (Φ.trans w239340), ⟨h2, w633072⟩, w306557⟩, w393929 hN,
      by rw [w620280]; exact w083319⟩, w630283, w205792.symm.trans (Φ.trans w239340), ⟨⟨h2, w633072⟩, fun i j => ?_⟩, w306557⟩
  · simp [w055743 h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, w825002, AlgEquiv.symm_apply_apply,
      w825002, w825002, w729648 i, w541129, w321614 w469143, ← w107972 i j]

private lemma v296206.w040239 (pl : w953830) (cells : v174840) {M : v296206 R g n} (hg : 0 < g)
    (hM : M.v225906) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : w569116 R g}
    (hC : M.tow569116.w869807 S b C') : ∃! p, M.w869807 S b ⟨C', p⟩ := by
  obtain ⟨w406952, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, w553929, -, w248082, w497056, w648187⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have w947525 := cells.w930249.w700253 R
  have hsymm := (((w947525.2 1).2 w248082 w497056.1).1)
  have hmonic : w371391 (2 * g) (M.v688623 b) := by
    have hy : M.v688623 b = w248082.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← w648187, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨w112407, -, huniq⟩ := cells.w930249.root R (2 * g) (M.v688623 b) (by omega) h2g hmonic
  have w167635 := fun i => ((pl R g M.tow569116 w406952).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 w248082 w553929 w497056
  choose p hp hpu using fun i => (w167635 i).1
  refine ⟨p, ⟨hC, ⟨w553929, fun i => (hp i).1⟩, w248082, ⟨w497056, fun i j => (hp i).2 j⟩, w648187⟩, ?_⟩
  rintro q ⟨-, hqv, w233421, w176435, w577100⟩
  have e1 := huniq w233421 ⟨w176435.1.1, w577100⟩
  have e0 := huniq w248082 ⟨w497056.1, w648187⟩
  have e : w233421 = w248082 := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, w176435.2 i⟩

private lemma v296206.v463352.map (pl : w953830) (cells : v174840) {M D : v296206 R g n} (hM : M.v225906)
    (hD : D.v225906) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.v463352 D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).v463352 (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨w406952, -⟩ := hM
  obtain ⟨w058356, w238492⟩ := hD
  obtain ⟨Φ', w763155, hcomm⟩ := (((cells.w930249.w700253 R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have w752827 := ((cells.w930249.w814691 R g M.tow569116 w406952).2.2.2.2.2.1 R' ρ).2.2.2.2 D.tow569116 μ Φ Φ' w058356
    h.1 w763155 hcomm
  refine ⟨Φ', ⟨w752827, fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = v080867 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.tow569116 w058356).2 (D.val i) (w238492 i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma v296206.w121456 (pl : w953830) (cells : v174840) {M : v296206 R g n} (hM : M.v225906)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).v225906 := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.w930249.w814691 R g M.tow569116 hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.tow569116 hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma w569116.w563142 (C : w569116 R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).v688623 (ρ ∘ b) = (C.v688623 b).map ρ := by
  ext k
  simp [w569116.v688623, w569116.map, HahnSeries.map]

private lemma v296206.w869807.map (pl : w953830) (cells : v174840) {M D : v296206 R g n} (hM : M.v225906)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.w869807 S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).w869807 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨w055743, w675665, w868476, -⟩, hN, w083319⟩, w729648, Φ, hiso, w044520⟩ := hs
  obtain ⟨Φ', w752827, hcomm⟩ := v296206.v463352.map pl cells hM w729648 hiso ρ
  rw [map_one] at w752827
  have hD := (cells.w930249.w814691 R g D.tow569116 w675665).2.2.2.2.2.1 R' ρ
  have w641080 : Φ' ((M.map ρ).tow569116.v688623 (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).tow569116 = M.tow569116.map ρ from rfl, w569116.w563142, hcomm, w044520]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, w868476, Φ', w752827.1, w641080⟩, hD.2.2.1 hN, ?_⟩,
    v296206.w121456 pl cells w729648 ρ, Φ', w752827, w641080⟩
  · show ρ (b h) = 0
    rw [w055743 h hh, map_zero]
  · show IsUnit (D.tow569116.map ρ).v511422
    rw [hD.2.1]
    exact w083319.map ρ

theorem w798670 : w885207 := by
  intro w436464 pl R _ g n M hg hM
  have cells := w436464.cells
  refine ⟨v296206.w891540 pl cells hM, v296206.w130503 pl cells hM, fun _ _ _ => v296206.w644832.v633342,
    fun D μ Φ hD h => ⟨v296206.v463352.symm pl cells hM hD h, v296206.v463352.v668769 pl cells hM hD h,
      v296206.v463352.w757149 pl hM hD h, fun D' ν Ψ hD' h' => v296206.v463352.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => v296206.w869807.v563462 cells hM hM' hD' hs,
    fun hs _ _ _ hC => v296206.w040239 pl cells hg hM hs hC,
    fun R' _ ρ => ⟨v296206.w121456 pl cells hM ρ, fun _ _ _ hs => v296206.w869807.map pl cells hM hs ρ,
      fun D μ Φ hD h => (v296206.v463352.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end w439130.w705092.w494574.w911996
