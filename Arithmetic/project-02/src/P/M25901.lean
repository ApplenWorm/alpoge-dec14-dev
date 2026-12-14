import P.M30599

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996.w047737

open w439130.w705092 w439130.w705092.w541206 w439130.w705092.w494574

private theorem w485700 {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem w127389 {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    v080867 p (y + z) = v080867 p y + v080867 p z := by
  unfold v080867
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (w485700 p y) (w485700 p z)

private theorem w541129 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    v080867 p (c • y) = c * v080867 p y := by
  unfold v080867
  rw [mul_finsum' _ _ (w485700 p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem w505549 {R : Type} [CommRing R] (p : ℕ → R) : v080867 p 0 = 0 := by
  simp [v080867]

private theorem w533330 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have w112245 : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) w112245
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def v938832 (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem w108018 {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (v938832 F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem w242653 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem w598538 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    v938832 F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [w108018, w541206.w752861, w242653]
  by_cases h : n = 0 <;> simp [h]

private theorem w274456 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [w242653, w541206.w752861]

theorem w695948 (w436464 : w900437) (w158682 : w953830) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : w569116 F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.v225906) (hΦ : w575226 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, w884527 C (p i)) (w333295 : ∀ i (a : A), χ i a = v080867 (p i) (Φ a))
    (D : v296206 E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.v225906)
    (hiso : ((⟨C, p⟩ : v296206 F g n).map (algebraMap F E)).v463352 D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v ι μ := by
  have hS := w436464.cells.w930249
  have hΨ : (C.map (algebraMap F E)).v463352 D.tow569116 1 Ψ := hiso.1
  set w437681 : Eˣ := Units.mk0 μ hμ with w069185
  have w624881 : ∀ n : ℤ, ((w437681 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, w069185, Units.val_mk0]
  obtain ⟨σ, hσ, w617200⟩ := ((hS.w700253 E).2 w437681).1
  let ρ : A →+* E⸨X⸩ := (v938832 F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (v938832 F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, w598538, w274456,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  have w890727 := ((hS.w814691 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have w772245 : ∀ i, w884527 (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((w158682 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have w106902 : ∀ i (a : A), algebraMap F E (χ i a) = v080867 (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [w333295]
    exact (((w158682 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have w895817 : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = v080867 (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, w106902]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, w505549]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', w725074⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), w127389, hci, w725074]
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), w541206.w825002, w541206.w825002, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), w541129, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, w709795⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (v938832 F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [w108018, h1 m hm, map_zero]
    obtain ⟨h3, w492195⟩ := hΨ.1 n _ h2
    obtain ⟨h4, w300638⟩ := hσ n _ h3
    have w107972 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (v938832 F E (Φ f.1)))).coeff n = _
      rw [w300638, w492195, w108018, w709795, w624881]
      simp
    have w713276 : (ι f).coeff n ≠ 0 := by
      rw [w107972]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := w533330 (fun m hm => by rw [hι]; exact h4 m hm) w713276
    refine ⟨ho, ?_⟩
    rw [hl, w107972, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have w295639 : w371391 k (D.f k) := (hS.w814691 E g D.tow569116 hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have w303194 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at w303194
      obtain ⟨a, ha, w110581⟩ := Subalgebra.mem_map.1 w303194
      refine ⟨⟨a, ha⟩, ?_⟩
      show v938832 F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← w110581]
      rfl
    have w176903 := ((hS.w814691 E g _ w890727).1 y).1 hy
    have w751302 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [w176903]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := w895817 y w751302
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, w617200, w624881, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have w180603 : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), w180603, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have w800715 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, w295639.2 m hm, mul_zero, mul_zero]
    have w313712 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, w295639.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := w533330 w800715 (by rw [w313712]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, w313712], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [w800715 m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, w569116.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have w107972 : v080867 (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((w158682 E g _ w890727).2 _ (w772245 i)).2.2.2.2.2 D.tow569116 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((w158682 E g D.tow569116 hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← w107972, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end w439130.w705092.w494574.w911996.w047737
