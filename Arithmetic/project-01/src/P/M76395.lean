import P.M32806
import P.M81133
set_option autoImplicit false
noncomputable section
namespace w803620.w254386
open Module Submodule Set Pointwise MvPowerSeries Filter

section
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] {q : ℕ} (τ : F →ₐ[k] MvPowerSeries (Fin q) F)
  {s s' : MvPowerSeries (Fin q) K}
theorem w516983 {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : v762676 τ u c ∈ w380327 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem w009431 {U : Set K} {u : K} (h : u ∈ U) (c : F) : C u * MvPowerSeries.map (algebraMap F K) (τ c) ∈ w380327 τ U := by
  have := w516983 τ (fun _ : Unit => u) (fun _ => c) fun _ => h
  rwa [v762676, Fintype.sum_unique] at this
theorem w751369 {U : Set K} {u : K} (h : u ∈ U) : C u ∈ w380327 τ U := by
  have := w009431 τ h 1
  rwa [map_one, map_one, mul_one] at this
variable {τ}
theorem w300645 {U : Set K} (h : s ∈ w380327 τ U) (h' : s' ∈ w380327 τ U) : s + s' ∈ w380327 τ U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨m, u', c', hu', rfl⟩ := h'
  have := w516983 τ (U := U) (Sum.elim u u') (Sum.elim c c') fun i => Sum.casesOn i (fun i => hu ⟨i, rfl⟩) fun i => hu' ⟨i, rfl⟩
  rwa [v762676, Fintype.sum_sum_type] at this
theorem w442196 {U : Set K} (h : s ∈ w380327 τ U) (γ : Fin q →₀ ℕ) : coeff γ s ∈ span F U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  rw [v762676, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact smul_mem _ _ (subset_span (hu ⟨i, rfl⟩))
variable [Algebra k K] {U : Submodule k K} {n m : ℕ}
theorem w370546 (h : s ∈ w380327 τ ((U ^ n :) : Set K)) (h' : s' ∈ w380327 τ ((U ^ m :) : Set K)) : s * s' ∈ w380327 τ ((U ^ (n + m) :) : Set K) := by
  obtain ⟨a, u, c, hu, rfl⟩ := h
  obtain ⟨b, u', c', hu', rfl⟩ := h'
  have := w516983 τ (U := ((U ^ (n + m) :) : Set K)) (fun p : Fin a × Fin b => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun p => by
    rw [pow_add]
    exact mul_mem_mul (hu ⟨p.1, rfl⟩) (hu' ⟨p.2, rfl⟩)
  have e : v762676 τ u c * v762676 τ u' c' = v762676 τ (fun p : Fin a × Fin b => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [v762676, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rwa [e]
variable (τ U) in
def w915273 (n : ℕ) (g : MvPowerSeries (Fin q) K) : Prop := ∃ w : K, w ≠ 0 ∧ C w * g ∈ w380327 τ ((U ^ n :) : Set K)
theorem w915273.mul (h : w915273 τ U n s) (h' : w915273 τ U m s') : w915273 τ U (n + m) (s * s') := by
  obtain ⟨w, w579066, h⟩ := h
  obtain ⟨v, v0, h'⟩ := h'
  refine ⟨w * v, mul_ne_zero w579066 v0, ?_⟩
  rw [map_mul, mul_mul_mul_comm]
  exact w370546 h h'
theorem w057132 (hU : U ≠ ⊥) (n : ℕ) : w915273 τ U n 1 := by
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨u ^ n, pow_ne_zero _ u0, ?_⟩
  rw [mul_one]
  exact w751369 τ (Submodule.pow_mem_pow U hu n)
theorem w915273.mono (hU : U ≠ ⊥) (h : w915273 τ U n s) (l : n ≤ m) : w915273 τ U m s := by
  have := h.mul (w057132 hU (m - n))
  rwa [mul_one, Nat.add_sub_cancel' l] at this
theorem w859648 (hU : U ≠ ⊥) {T : Set (MvPowerSeries (Fin q) K)} (h : ∀ g ∈ T, w915273 τ U n g) (i : ℕ) : ∀ g ∈ T ^ i, w915273 τ U (n * i) g := by
  induction i with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    rw [Set.mem_one.1 hg]
    exact w057132 hU _
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).mul (h b hb)
theorem v460242 (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (h : U.FG) : FiniteDimensional F (span F (U : Set K)) := by
  obtain ⟨T, rfl⟩ := h
  rw [Submodule.span_span_of_tower]
  exact FiniteDimensional.span_finset F T
theorem w621362 (gen : IntermediateField.adjoin k {a | ∃ g ∈ (U : Set K), ∃ g' ∈ (U : Set K), a = g / g'} = ⊤) {t : F} {i : Fin q}
    (e : τ t = C t + X i) : ∃ c, w915273 τ U c (X i) := by
  obtain ⟨c, w, h1, h2, h3⟩ := v455516 U (a := algebraMap F K t) (by rw [gen]; exact IntermediateField.mem_top)
  refine ⟨c, w, h2, ?_⟩
  have e' : (C w * X i : MvPowerSeries (Fin q) K) = C w * MvPowerSeries.map (algebraMap F K) (τ t) + C (-(w * algebraMap F K t)) := by
    rw [e, map_add, map_C, map_X, map_neg, map_mul]
    ring
  rw [e']
  exact w300645 (w009431 τ h1 t) (w751369 τ ((U ^ c).neg_mem h3))
theorem w724403 {ι : Type} [Fintype ι] (f : ι → MvPowerSeries (Fin q) K) (h : ∀ i, f i ∈ w380327 τ (U : Set K)) : ∑ i, f i ∈ w380327 τ (U : Set K) := by
  refine Finset.sum_induction f (fun x => x ∈ w380327 τ (U : Set K)) (fun _ _ ha hb => w300645 ha hb) ?_ fun i _ => h i
  have := w751369 τ (U := (U : Set K)) U.zero_mem
  rwa [map_zero] at this
theorem w083519 (w713276 : U ≠ ⊥) (hq : 0 < q) {c a B j : ℕ} {S : Set (MvPowerSeries (Fin q) K)} (w427920 : S.Finite) (hS : ∀ g ∈ S, w915273 τ U 1 g)
    (ho : ∀ g ∈ S, (a : ℕ∞) ≤ g.order) (hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), w915273 τ U c g)
    (hB : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ^ B ≤ Ideal.span S) (hj : c * B ≤ j) :
    ∃ (n : ℕ) (g : Fin n → MvPowerSeries (Fin q) K), (∀ i, w915273 τ U (2 * j) (g i)) ∧ v658437 g ∧ (a * j + q - 1).choose q ≤ n := by
  have hE : ∀ i < j, ∀ d < B, S ^ i * range (X : Fin q → MvPowerSeries (Fin q) K) ^ d ⊆ {g | w915273 τ U (2 * j) g} := by
    intro i hi d hd z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hz
    have l : c * d ≤ c * B := Nat.mul_le_mul_left c hd.le
    have l' : 1 * i + c * d ≤ 2 * j := by omega
    exact w915273.mono w713276 (w915273.mul (w859648 w713276 hS i x hx) (w859648 w713276 hY d y hy)) l'
  obtain ⟨n, g, h1, h2, h3⟩ := v113546 (K := K) (m := Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K))) v807956 w427920 (finite_range _) rfl hB hE
  exact ⟨n, g, fun i => (h1 i).1, h2, low hq (a * j) (Ideal.span S ^ j) (v121985 ho j) g fun f => h3 f Submodule.mem_top⟩
theorem w938614 [IsScalarTower k F K] (hU : U.FG) (hτ : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (g : Fin n → MvPowerSeries (Fin q) K)
    (h1 : ∀ i, w915273 τ U (2 * j) (g i)) (h2 : v658437 g) (fin : (w047340 τ ((U ^ (3 * j) :) : Set K)).Finite) :
    finrank F (span F ((U ^ j :) : Set K)) * n ≤ (w047340 τ ((U ^ (3 * j) :) : Set K)).ncard * finrank F (span F ((U ^ (3 * j) :) : Set K)) := by
  choose w w579066 hw using h1
  have f1 := v460242 F (hU.pow j)
  have w207706 := v460242 F (hU.pow (3 * j))
  obtain ⟨u, u1, -, w780697⟩ := Submodule.exists_fun_fin_finrank_span_eq F ((U ^ j :) : Set K)
  obtain ⟨τ', e⟩ : ∃ τ' : F →+* MvPowerSeries (Fin q) K, ∀ f, τ' f = MvPowerSeries.map (algebraMap F K) (τ f) :=
    ⟨(MvPowerSeries.map (algebraMap F K)).comp τ.toRingHom, fun _ => rfl⟩
  refine v655071 τ' (fun f => by rw [e, constantCoeff_map, hτ]) g h2 w w579066 u w780697 (span F ((U ^ (3 * j) :) : Set K))
    (w380327 τ ((U ^ (3 * j) :) : Set K)) (fun c => w724403 _ fun p => ?_) (fun s hs γ => w442196 hs γ) _ fin fun s hs γ a1 a2 => ⟨s, hs, a1, a2⟩
  rw [e, ← mul_assoc, mul_comm _ (C (u p.2)), show 3 * j = j + 2 * j by omega]
  exact w370546 (w009431 τ (u1 p.2) (c p)) (hw p.1)
end

theorem w206821 (w786356 : w803620.w785269) : w803620.w171515 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U ty hU w713276 gen hq a N S hS hN
  have hX : ∀ i, ∃ c, w915273 τ U c (X i) := fun i => w621362 gen ((w786356.1 k F ty.tow387038.fg (Fin q) t D ty.tow387038).2 τ ty i)
  choose c hc using hX
  have hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), w915273 τ U (Finset.univ.sup c) g := by
    rintro _ ⟨i, rfl⟩
    exact (hc i).mono w713276 (Finset.le_sup (f := c) (Finset.mem_univ i))
  have hS1 : ∀ g ∈ (S : Set (MvPowerSeries (Fin q) K)), w915273 τ U 1 g := fun g hg => ⟨1, one_ne_zero, by
    rw [map_one, one_mul, pow_one]
    exact (hS g hg).1⟩
  have hr : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ≤ (Ideal.span (S : Set (MvPowerSeries (Fin q) K))).radical :=
    Ideal.span_le.2 (range_subset_iff.2 fun i => Ideal.mem_radical_iff.2 ⟨N, hN i⟩)
  obtain ⟨B, hB⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (Submodule.fg_span (finite_range _))
  refine (eventually_ge_atTop (Finset.univ.sup c * B)).mono fun j hj fin => ?_
  obtain ⟨n, g, h1, h2, l1⟩ := w083519 w713276 hq S.finite_toSet hS1 (fun s hs => (hS s hs).2) hY hB hj
  unfold v857391
  exact (Nat.mul_le_mul_left _ l1).trans (w938614 hU ty.const g h1 h2 fin)

end w803620.w254386
