import P.M03505

noncomputable section

open NumberField
open scoped LaurentSeries

namespace w439130.w705092.w494574.w181039
open w541206 w541206.v476208 v211053

private theorem w811699 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : w569116 R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [w569116.map]
  congr 1

private def v942309 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem w399461 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : v942309 w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ v942309 w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

section w170950

private lemma w668704 {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g) (w313712 : C.f 0 = 1)
    (hmul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span R (Set.range C.f) := by
  have hleft : ∀ i, ∀ z ∈ Submodule.span R (Set.range C.f), C.f i * z ∈ Submodule.span R (Set.range C.f) := by
    intro i z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hmul i j
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [w075639, mul_left_comm, ← w075639]
      exact Submodule.smul_mem _ _ hz
  have hclosed : ∀ x ∈ Submodule.span R (Set.range C.f), ∀ z ∈ Submodule.span R (Set.range C.f),
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x hx z hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hleft i z hz
    | zero => simp
    | add x x' _ _ hx hx' =>
      rw [add_mul]
      exact Submodule.add_mem _ hx hx'
    | smul r x _ hx =>
      rw [w075639, mul_assoc, ← w075639]
      exact Submodule.smul_mem _ _ hx
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [← mul_one (algebraMap R R⸨X⸩ r), ← w075639, ← w313712]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
  | mul x z _ _ hx hz => exact hclosed x hx z hz

private lemma w511546 {K : Type} [Field K] {y : K⸨X⸩} {n : ℤ} (hlt : ∀ m < n, y.coeff m = 0)
    (hn : y.coeff n ≠ 0) : y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.mp fun h => ?_)
  exact HahnSeries.coeff_order_eq_zero.not.mpr hy (hlt _ h)

variable {F : Type} [Field F] (O : Subring F)

private lemma w724377 (r : O) : algebraMap O F⸨X⸩ r = HahnSeries.single 0 (r : F) := by
  rw [HahnSeries.algebraMap_apply']
  ext n
  simp [PowerSeries.algebraMap_apply, HahnSeries.coeff_single]
  rfl

local instance : @IsScalarTower O F F⸨X⸩ _ (Algebra.toSMul : SMul F F⸨X⸩) (Algebra.toSMul : SMul O F⸨X⸩) :=
  IsScalarTower.of_algebraMap_eq (R := O) (S := F) (A := F⸨X⸩) fun r => by rw [w724377, w752861]; rfl

private def v926054 : O⸨X⸩ →ₐ[O] F⸨X⸩ where
  toFun x := x.map O.subtype
  map_one' := by
    ext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' _ _ := HahnSeries.map_mul (f := (O.subtype : O →+* F).toNonUnitalRingHom)
  map_zero' := by
    ext n
    simp
  map_add' _ _ := by
    ext n
    simp
  commutes' r := by
    rw [w724377, w752861]
    ext n
    by_cases hn : n = 0 <;> simp [hn]

private lemma w899460 : Function.Injective (v926054 O) := fun x y h => by
  ext n
  exact congrArg (fun z : F⸨X⸩ => z.coeff n) h

private lemma w242927 (r : O) (x : O⸨X⸩) : v926054 O (r • x) = (r : F) • v926054 O x := by
  ext n
  change ((r • x).coeff n : F) = (r : F) • ((x.coeff n : O) : F)
  simp

private lemma w093989 {f : ℕ → O⸨X⸩} {x : O⸨X⸩} (hx : x ∈ Submodule.span O (Set.range f)) :
    v926054 O x ∈ Submodule.span F (Set.range fun j => v926054 O (f j)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [w242927]
    exact Submodule.smul_mem _ _ hy

variable {O} {g : ℕ} (D : w569116 O g)

private lemma w054035 (hD : D.v225906) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ Submodule.span F (Set.range (D.map O.subtype).f) := by
  refine w668704 _ ?_ (fun i j => ?_) hy
  · change v926054 O (D.f 0) = 1
    rw [hD.one, map_one]
  · have h := w093989 O (hD.mul i j)
    rw [map_mul] at h
    exact h

private lemma w722127 {y : F⸨X⸩} (hy : y ∈ D.ring.map (v926054 O)) : y ∈ (D.map O.subtype).ring := by
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hy
  clear hy
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O F F⸨X⸩]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z _ _ hx hz =>
    rw [map_mul]
    exact mul_mem hx hz

private lemma w140599 (hD : D.v225906) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ D.ring.map (v926054 O) ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro h n
    obtain ⟨z, -, rfl⟩ := Subalgebra.mem_map.mp h
    exact (z.coeff n).2
  · intro hint
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (w054035 D hD hy)
    have hc : ∀ j ∉ D.w658876, (c.sum fun i a => a • (D.map O.subtype).f i).coeff (-(j : ℤ)) = c j := by
      intro j hj
      rw [Finsupp.sum, HahnSeries.coeff_sum, Finset.sum_eq_single j]
      · change c j • ((D.f j).coeff (-(j : ℤ)) : F) = c j
        simp [hD.w730648 j hj j hj]
      · intro i _ hij
        change c i • ((D.f i).coeff (-(j : ℤ)) : F) = 0
        by_cases hi : i ∈ D.w658876
        · rw [hD.zero i hi]
          simp
        · simp [hD.w730648 i hi j hj, Ne.symm hij]
      · intro hj'
        simp [Finsupp.notMem_support_iff.mp hj']
    rw [Finsupp.sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ D.w658876
    · change c i • v926054 O (D.f i) ∈ _
      rw [hD.zero i hi, map_zero, smul_zero]
      exact zero_mem _
    · have hci : c i ∈ O := hc i hi ▸ hint _
      refine Subalgebra.mem_map.mpr ⟨(⟨c i, hci⟩ : O) • D.f i,
        w806388 _ _ (Algebra.subset_adjoin ⟨i, rfl⟩), ?_⟩
      rw [w242927]
      rfl

private lemma w636415 (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) (μ : Fˣ)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hD : D.v225906) (hΦ : w575226 μ Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring) (w387345 : Algebra.Smooth O D.ring) :
    w886879 g w ((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val) (μ : F)
      ((D.ring.map (v926054 O)).comap (((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val).restrictScalars O)) := by
  let ι : A →ₐ[F] F⸨X⸩ := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val
  have hι : Function.Injective ι := Φ.injective.comp Subtype.val_injective
  let P : Subalgebra O F⸨X⸩ := D.ring.map (v926054 O)
  let B : Subalgebra O A := P.comap (ι.restrictScalars O)
  have hAD : ∀ y, y ∈ (D.map O.subtype).ring ↔ ∃ a : A, ι a = y := by
    intro y
    rw [← hA, Subalgebra.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩
  have hB : ∀ a : A, a ∈ B ↔ ι a ∈ P := fun a => Iff.rfl
  change w886879 g w ι (μ : F) B
  refine ⟨⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, fun f => ?_, ?_, ?_⟩
  · by_cases hf : (f : F⸨X⸩) = 0
    · have h0 : ι f = 0 := by
        change Φ f = 0
        rw [hf, map_zero]
      simp [h0, hf]
    · have h := hΦ (f : F⸨X⸩).order f (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
      have hlead : (f : F⸨X⸩).coeff (f : F⸨X⸩).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf
      have w472461 : (ι f).order = (f : F⸨X⸩).order :=
        w511546 (y := Φ f) h.1 (by rw [h.2]; exact mul_ne_zero (Units.ne_zero _) hlead)
      refine ⟨w472461, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w472461]
      change (Φ f).coeff _ = _
      rw [h.2, Units.val_zpow_eq_zpow_val, Algebra.algebraMap_self, RingHom.id_apply]
  · have w105152 : k ∉ D.w658876 := fun hk' => by
      have := (hD.range k hk').2
      have := hk.1
      omega
    have hlt : ∀ n : ℤ, n < -(k : ℤ) → ((D.map O.subtype).f k).coeff n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ D.w658876 := fun h => by
        have := (hD.range m h).2
        have := hk.1
        omega
      change (((D.f k).coeff (-(m : ℤ)) : O) : F) = 0
      rw [hD.w730648 k w105152 m hm]
      split_ifs with w062960
      · omega
      · rfl
    have w578897 : ((D.map O.subtype).f k).coeff (-(k : ℤ)) = 1 := by
      change (((D.f k).coeff (-(k : ℤ)) : O) : F) = 1
      simp [hD.w730648 k w105152 k w105152]
    have w414317 : ((D.map O.subtype).f k).order = -(k : ℤ) :=
      w511546 hlt (by rw [w578897]; exact one_ne_zero)
    refine ⟨(D.map O.subtype).f k, Submodule.subset_span ?_, w414317, ?_, fun n => (hO _).mp ((D.f k).coeff n).2⟩
    · exact (hAD _).mp (Algebra.subset_adjoin ⟨k, rfl⟩)
    · rw [HahnSeries.leadingCoeff_eq, w414317, w578897]
  · rw [hB, w140599 D hD ((hAD _).mpr ⟨f, rfl⟩)]
    exact forall_congr' fun n => hO _
  · have key : ∀ y ∈ Submodule.span F (Set.range (D.map O.subtype).f),
        ∃ a ∈ Submodule.span F (B : Set A), ι a = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        obtain ⟨b, hb⟩ := (hAD _).mp (Algebra.subset_adjoin ⟨j, rfl⟩ :
          (D.map O.subtype).f j ∈ (D.map O.subtype).ring)
        refine ⟨b, Submodule.subset_span ((hB b).mpr ?_), hb⟩
        rw [hb]
        exact Subalgebra.mem_map.mpr ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero ι⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, rfl⟩ := hz
        exact ⟨a + b, add_mem ha hb, map_add ι a b⟩
      | smul c y _ hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        refine ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← w075639]
    rw [eq_top_iff]
    rintro a -
    obtain ⟨a', ha', he⟩ := key (ι a) (w054035 D hD ((hAD _).mpr ⟨a, rfl⟩))
    rwa [hι he] at ha'
  · have hP : B.map (ι.restrictScalars O) = P := by
      ext y
      constructor
      · intro hy
        obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hy
        exact hb
      · intro hy
        obtain ⟨a, rfl⟩ := (hAD y).mp (w722127 D hy)
        exact Subalgebra.mem_map.mpr ⟨a, hy, rfl⟩
    let e₁ : D.ring ≃ₐ[O] P := Subalgebra.equivMapOfInjective D.ring (v926054 O) (w899460 O)
    let e₂ : B ≃ₐ[O] B.map (ι.restrictScalars O) := Subalgebra.equivMapOfInjective B _ hι
    exact Algebra.Smooth.of_equiv ((e₁.trans (Subalgebra.equivOfEq _ _ hP.symm)).trans e₂.symm)


private lemma w481164 (w814691 : w589792) (A : Subalgebra F F⸨X⸩) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (T : Set A)
    (hD : D.v225906) (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring)
    (hT : (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val '' T = (D.map O.subtype).f '' Set.Iic (4 * g + 1)) :
    Algebra.adjoin O T = (D.ring.map (v926054 O)).comap (((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val).restrictScalars O) := by
  let ι : A →ₐ[F] F⸨X⸩ := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val
  have hι : Function.Injective (ι.restrictScalars O) := Φ.injective.comp Subtype.val_injective
  have hP : D.ring.map (v926054 O) = Algebra.adjoin O ((D.map O.subtype).f '' Set.Iic (4 * g + 1)) := by
    rw [(w814691 O g D hD).2.2.2.1, AlgHom.map_adjoin, Set.image_image]
    rfl
  have hrange : ∀ y ∈ D.ring.map (v926054 O), ∃ a : A, ι a = y := by
    intro y hy
    have hy' : y ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := hA ▸ w722127 D hy
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy'
    exact ⟨⟨a, ha⟩, rfl⟩
  apply Subalgebra.map_injective hι
  rw [AlgHom.map_adjoin, AlgHom.coe_restrictScalars', hT, ← hP]
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := hrange y hy
    exact Subalgebra.mem_map.mpr ⟨a, hy, rfl⟩
  · intro hy
    obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hy
    exact hb

private lemma w379502 (w183245 : w151119.w002023) (w814691 : w589792)
    (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (T : Set A) (hg : 0 < g)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (w740289 : w (small g) = 1) (hD : D.v225906)
    (w099030 : D.w184541 (fun _ : Unit => 1)) (hΦ : w575226 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring)
    (hT : (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val '' T = (D.map O.subtype).f '' Set.Iic (4 * g + 1)) :
    w886879 g w ((Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val) 1 (Algebra.adjoin O T) := by
  have w107972 : ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rw [hO, hO, map_inv₀]
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring F, V.toSubring = O := ⟨{ O with mem_or_inv_mem' := w107972 }, rfl⟩
  have : IsIntegrallyClosed O := by
    rw [← hV]
    infer_instance
  have hunit : IsUnit (small g : O) := by
    have w713276 : ((small g : ℕ) : F) ≠ 0 := fun h => by
      rw [h, map_zero] at w740289
      exact zero_ne_one w740289
    refine isUnit_iff_exists_inv.mpr ⟨⟨((small g : ℕ) : F)⁻¹, (hO _).mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, w740289, inv_one]
    · simp [w713276]
  have h := w636415 D A w 1 Φ hO hD hΦ hA (w183245 O g D hg hunit hD w099030)
  rw [Units.val_one] at h
  rwa [w481164 D w814691 A Φ T hD hA hT]

end w170950

theorem w260669 : w927249 := by
  intro cells w183245 F _ _ g A hg hA
  classical
  obtain ⟨C, Φ, w553929, -, w177481, w742565, hΦ, hAC, -⟩ := cells.w513182 F g A hg hA
  set S : Subring F := Subring.closure (insert ((small g : F)⁻¹)
    ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (w740608 g : Set (ℕ × ℤ)))) with hS
  have w419358 : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have w485414 : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [w419358])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.w930249.generate F S g C hg w485414 w553929).2 w177481
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, w841912, w005335, -, -⟩ := (cells.w930249.w814691 F g C w553929).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.w977282 S g C₀ hg w485414 w841912
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (w742565 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [w811699, w005335] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  have hpre : ∀ l, Φ.symm (C.f l) ∈ A := by
    intro l
    have h : C.f l ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := hAC ▸ Algebra.subset_adjoin ⟨l, rfl⟩
    obtain ⟨a, ha, he⟩ := Subalgebra.mem_map.mp h
    have w681963 : Φ.symm (C.f l) = a := by
      rw [← he]
      exact Φ.symm_apply_apply a
    exact w681963 ▸ ha
  let T : Finset A := (Finset.Iic (4 * g + 1)).image fun l => ⟨Φ.symm (C.f l), hpre l⟩
  have w757620 : (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val '' (T : Set A) = C.f '' Set.Iic (4 * g + 1) := by
    rw [Finset.coe_image, Set.image_image, Finset.coe_Iic]
    exact Set.image_congr fun l _ => Φ.apply_symm_apply (C.f l)
  have w736504 : Algebra.adjoin F (T : Set A) = ⊤ := by
    apply Subalgebra.map_injective (f := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val)
      (Φ.injective.comp Subtype.val_injective)
    rw [AlgHom.map_adjoin, w757620, ← (cells.w930249.w814691 F g C w553929).2.2.2.1, ← hAC, Algebra.map_top,
      AlgHom.range_comp, Subalgebra.range_val]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (w740608 g : Set (ℕ × ℤ))) \ {0} with w512847
  have w793715 : Z.Finite :=
    ((Set.toFinite _).union ((w740608 g).finite_toSet.image _)).subset Set.sdiff_subset
  refine ⟨T, w736504, Filter.eventually_cofinite.2
    ((w793715.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_)⟩
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have w313712 : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (w740608 g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have w628883 : w (small g : F) = 1 := w313712 _ w419358 (Or.inl rfl)
  have w780382 : w ((δ l : S) : F) = 1 := w313712 _ hl (Or.inr (Or.inl rfl))
  have w799368 : S ≤ v942309 w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, w628883, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (w313712 _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set j := Subring.inclusion w799368 with hj
  have hsub : (v942309 w).subtype.comp j = S.subtype := by
    ext x
    rfl
  have hD := (cells.w930249.w814691 S g C₀ w841912).2.2.2.2.2.1 (v942309 w) j
  have w134881 : (C₀.map j).map (v942309 w).subtype = C := by
    rw [← w811699, hsub, w005335]
  refine ⟨_, v942309 w, w379502 (C₀.map j) w183245 cells.w930249.w814691 A w.1 Φ T hg
    (fun a => Iff.rfl) w628883 hD.1 ?_ hΦ ?_ ?_⟩
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp j)
      rw [w811699] at h
      refine h.mp ⟨l, ?_⟩
      exact (w399461 w (j (δ l)) w780382).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [w134881, hAC]
  · rw [w134881]
    exact w757620

end w439130.w705092.w494574.w181039
