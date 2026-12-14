module

public import P.M93813
public import P.M86648
public import P.M66847
public import P.M98406

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184
open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

theorem w436413 (l : w433119 p) (τ : ℍ) : w285655 l τ = w906365 l τ / ModularForm.discriminant τ := by
  cases l <;> simp [w285655, w510283, w582721, w906365]

theorem w914575 (l : w433119 p) : w277434 (w582721 l) = w651081 l := by
  cases l <;> simp [w277434, w582721, w651081]

theorem w261718 (l : w433119 p) (τ : ℍ) : w285655 l τ ≠ 0 :=
  w436413 l τ ▸ div_ne_zero (w381132 l τ) (ModularForm.discriminant_ne_zero τ)

theorem w886318 (l : w433119 p) : MDiff (w285655 l) := by
  rw [funext (w436413 l), UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.1 (w262407 l)).div
    (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo') fun _ _ => ModularForm.discriminant_ne_zero _

theorem w881433 (n : Option (ZMod p) → ℕ) (τ : ℍ) : w659994 n τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (w261718 l τ)

theorem w647834 (n : Option (ZMod p) → ℕ) : MDiff (w659994 n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact DifferentiableOn.fun_finset_prod fun l _ => (UpperHalfPlane.mdifferentiable_iff.1 (w886318 l)).pow _

theorem w364173 (n n' : Option (ZMod p) → ℕ) (τ : ℍ) : w659994 (n + n') τ = w659994 n τ * w659994 n' τ := by
  simp [w659994, pow_add, Finset.prod_mul_distrib]

theorem w325253 (n n' : Option (ZMod p) → ℕ) : w461127 (n + n') = w461127 n + w461127 n' := by
  simp [w461127, add_mul, Finset.sum_add_distrib]

theorem w167645 (n : w433119 p → ℕ) (τ : ℍ) : (p : ℂ) ^ (12 * n none) * w659994 n τ = ∏ l, w673039 l τ ^ n l := by
  simp only [w659994, Fintype.prod_option, w673039, w436413, ↓reduceIte, reduceCtorEq, pow_zero, one_mul,
    mul_div_assoc, mul_pow, pow_mul, mul_assoc, one_pow]

theorem w349017 (g : SL(2, ℤ)) : (v040221 p g.1).det ≠ 0 := by simp [H.w019863]

theorem w137529 (g : SL(2, ℤ)) {n n' : w433119 p → ℕ} (h : ∀ l, n' (w428181 (v040221 p g.1) l) = n l) (τ : ℍ) :
    (p : ℂ) ^ (12 * n' none) * w659994 n' (g • τ) = (p : ℂ) ^ (12 * n none) * w659994 n τ := by
  rw [w167645, w167645, ← (w911360 (w349017 g)).prod_comp]
  simp only [h, w730155]

theorem w687034 (k : Fin 2) (u : Fin 2 → ZMod p) :
    w939442 k none u = if k = 0 then !![0, u 0; 0, u 1] else !![u 1, -u 0; 0, 0] := by
  unfold w939442
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [w582721, adjugate_fin_two, vecMulVec_apply, one_apply]

theorem w824298 (k : Fin 2) (κ : ZMod p) (u : Fin 2 → ZMod p) :
    w939442 k (some κ) u = if k = 0 then !![u 0, u 0 * κ; u 1, u 1 * κ] else !![u 1 * κ, -(u 0 * κ); -u 1, u 0] := by
  unfold w939442
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [w582721, adjugate_fin_two, vecMulVec_apply]

theorem w196333 (k : Fin 2) (l : w433119 p) (u : Fin 2 → ZMod p) : (w939442 k l u).det = 0 := by
  cases l <;> simp only [w687034, w824298] <;> split_ifs <;> rw [det_fin_two_of] <;> ring

theorem w560741 (k : Fin 2) (l : w433119 p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) : w939442 k l u ≠ 0 := by
  intro h
  refine hu ?_
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  ext i
  cases l <;> simp only [w687034, w824298] at a b c d <;> split_ifs at a b c d <;> fin_cases i <;> simp_all

theorem w434771 (k : Fin 2) (l : w433119 p) (a : ZMod p) (u : Fin 2 → ZMod p) : w939442 k l (a • u) = a • w939442 k l u := by
  cases l <;> simp only [w687034, w824298] <;> split_ifs <;> simp [mul_assoc]

theorem w746939 (l : w433119 p) (u : Fin 2 → ZMod p) : (w939442 0 l u).adjugate = w939442 1 l u := rfl
theorem w710236 (l : w433119 p) (u : Fin 2 → ZMod p) : (w939442 1 l u).adjugate = w939442 0 l u := v167553.w671503 _

theorem w006112 (i y : ℕ) (U : Sub p) {a : ZMod p} (ha : a ≠ 0) (X : w892617 p) (m : ℝ) :
    wt i y U (a • X) m = wt i y U X m := by
  have h : w280460 U (a • X) ↔ w280460 U X :=
    ⟨H.w895442 ha, fun h => H.w895442 (inv_ne_zero ha) (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])⟩
  classical
  exact congrArg₂ (· + ·) (if_congr (U.smul_mem_iff ha) rfl rfl) (if_congr h rfl rfl)

theorem w720164 (i y : ℕ) (U : Sub p) {g h : w892617 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : w892617 p) (m : ℝ) :
    wt i y (v481252 g h U) (g * X * h) m = wt i y U X m := by
  classical
  exact congrArg₂ (· + ·) (if_congr (H.w512122 hg hh) rfl rfl) (if_congr (H.w855558 hg hh) rfl rfl)

theorem w778826.v491926 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {X : w892617 p} (hX : X.det = 0)
    {a : ZMod p} (ha : a ≠ 0) : c ψ 0 (a • X) = c ψ 0 X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.1
  exact Int.cast_injective (α := ℝ) 
    (by rw [h _ (by simp [hX]) (smul_ne_zero ha h0), h _ hX h0]; exact congrArg _ (w006112 _ _ ψ ha X 0))

theorem w778826.w466530 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (k : Fin 2) (l : w433119 p) :
    (w220534 k c ψ l : ℤ) = c ψ 0 (w939442 k l ![1, 0]) := by
  refine Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ).1 ?_)
  rw [(H.2.2 ψ hψ).2.2.2.2.2.1 _ (w196333 _ _ _) (w560741 _ _ (by simp))]
  exact mul_nonneg (Nat.cast_nonneg _) (w716387 _ _ _ _ _)

theorem w778826.w259703 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (k : Fin 2) (l : w433119 p) :
    (w220534 k c ψ l : ℝ) = N₀ * wt t.1 t.2 ψ (w939442 k l ![1, 0]) 0 := by
  rw [← (H.2.2 ψ hψ).2.2.2.2.2.1 _ (w196333 _ _ _) (w560741 _ _ (by simp)), ← H.w466530 hψ, Int.cast_natCast]

theorem w813561 (U : Sub p) {g h : w892617 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : w892617 p) :
    v167553.w839332 (v481252 g h U) (g * X * h) ↔ v167553.w839332 U X := by
  have e : Module.finrank (ZMod p) (v481252 g h U) = Module.finrank (ZMod p) U :=
    (Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, H.w731089 hg hh A⟩)
      U).finrank_eq.symm
  simp only [v167553.w839332, H.w512122 hg hh, H.w855558 hg hh, e]

theorem w854618 {k : Fin 2} {l l' : w433119 p} {g h A : w892617 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0)
    (e : ∀ u, g * w939442 k l u * h = w939442 k l' (A *ᵥ u)) (ψ : v167553 p) : ext k (v481252 g h ψ) N₀ l' = ext k ψ N₀ l := by
  classical
  unfold ext
  refine if_congr ⟨fun ⟨u, a, b⟩ => ?_, fun ⟨u, a, b⟩ =>
    ⟨A *ᵥ u, fun z => a (eq_zero_of_mulVec_eq_zero hA z), e u ▸ (w813561 ψ hg hh _).2 b⟩⟩ rfl rfl
  have r : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  exact ⟨A⁻¹ *ᵥ u, fun z => a (by rw [← r, z, mulVec_zero]), (w813561 ψ hg hh _).1 (by rwa [e, r])⟩

theorem w778826.w384920 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {k : Fin 2} {l l' : w433119 p} {g h A : w892617 p}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0) (h0 : A 1 0 = 0)
    (e : ∀ u, g * w939442 k l u * h = w939442 k l' (A *ᵥ u)) : w220534 k c (v481252 g h ψ) l' = w220534 k c ψ l := by
  have a : A 0 0 ≠ 0 := fun z => hA (by simp [det_fin_two, z, h0])
  have r : A *ᵥ ![1, 0] = A 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine Nat.cast_injective (R := ℝ) ?_
  rw [H.w259703 (ψ := v481252 g h ψ) (w461327.H.w920766 hg hh hψ), H.w259703 hψ]
  exact congrArg _ ((w006112 _ _ _ a _ 0).symm.trans (by rw [← w434771, ← r, ← e]; exact w720164 _ _ ψ hg hh _ 0))

theorem w716284 {g : w892617 p} (hg : g.det ≠ 0) (l : w433119 p) : ∃ a : ZMod p, a ≠ 0 ∧
    ∀ u, g * w939442 1 l u * 1 = w939442 1 (w428181 g l) ((a • (1 : w892617 p)) *ᵥ u) := by
  have k : ∀ l : w433119 p, ∃ ε : ZMod p, ε * ε = 1 ∧ ∀ u, w939442 1 l u = ε • vecMulVec (w460685 l) ![-u 1, u 0] := fun l => by
    cases l
    · exact ⟨-1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [w687034, w460685, vecMulVec_apply]⟩
    · exact ⟨1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [w824298, w460685, vecMulVec_apply, mul_comm]⟩
  obtain ⟨a, ha, e⟩ := w432695 hg l
  obtain ⟨ε, h1, e1⟩ := k l
  obtain ⟨ε', h2, e2⟩ := k (w428181 g l)
  refine ⟨ε * a * ε', mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h1) ha) (left_ne_zero_of_mul_eq_one h2),
    fun u => ?_⟩
  rw [smul_mulVec, one_mulVec, w434771, e1, e2, mul_one, Matrix.mul_smul, mul_vecMulVec, e, smul_vecMulVec, smul_smul,
    smul_smul, mul_assoc _ ε', h2, mul_one]

theorem w466026 {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) (l : w433119 p) : ∃ A : w892617 p, A.det ≠ 0 ∧ A 1 0 = 0 ∧
    ∀ u, !![1, 0; 0, s⁻¹] * w939442 k l u * !![1, 0; 0, s] = w939442 k (l.map (· * s)) (A *ᵥ u) := by
  cases l
  · refine ⟨!![s, 0; 0, 1], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, w687034]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp
  · refine ⟨!![1, 0; 0, s⁻¹], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, w824298]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

theorem w068013 {g : w892617 p} (hg : g.det ≠ 0) : ext 0 (g * ψ) N₀ = ext 0 ψ N₀ :=
  funext fun l => w854618 hg (by simp) hg (fun u => (mul_one _).trans (mul_vecMulVec _ _ _)) ψ

theorem w799802 {g : w892617 p} (hg : g.det ≠ 0) (ψ : v167553 p) (l : w433119 p) :
    ext 1 (g * ψ) N₀ (w428181 g l) = ext 1 ψ N₀ l := by
  obtain ⟨a, ha, e⟩ := w716284 hg l
  exact w854618 hg (by simp) (by simpa using ha) e ψ

theorem w778826.w234425 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {g : w892617 p} (hg : g.det ≠ 0) (l : w433119 p) :
    w220534 1 c (g * ψ) (w428181 g l) = w220534 1 c ψ l := by
  obtain ⟨a, ha, e⟩ := w716284 hg l
  exact H.w384920 hψ hg (by simp) (by simpa using ha) (by simp) e

theorem w761083 {s : ZMod p} (hs : s ≠ 0) (k l) :
    ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀ (Option.map (· * s) l) = ext k ψ N₀ l := by
  obtain ⟨A, a, -, e⟩ := w466026 hs k l
  rw [v167553.w422388]
  exact w854618 (by simpa using hs) (by simpa using hs) a e ψ

theorem w778826.w944340 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    w220534 k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) (Option.map (· * s) l) = w220534 k c ψ l := by
  obtain ⟨A, a, b, e⟩ := w466026 hs k l
  rw [v167553.w422388]
  exact H.w384920 hψ (by simpa using hs) (by simpa using hs) a b e

theorem w513548 {s : ZMod p} (hs : s ≠ 0) : Function.Bijective (Option.map (· * s) : w433119 p → w433119 p) :=
  (Equiv.mulRight₀ s hs).optionCongr.bijective

theorem w665539 {s : ZMod p} (hs : s ≠ 0) {n n' : Option (ZMod p) → ℕ} (h : ∀ l, n' (l.map (· * s)) = n l) :
    w461127 n' = w461127 n := by
  rw [w461127, ← (w513548 hs).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  cases l <;> simp [w914575, w651081]

theorem w317722 (ψ : v167553 p) (X : w892617 p) : v167553.w839332 ψ.v142131 X.adjugate ↔ v167553.w839332 ψ X :=
  or_congr (v167553.w027169 ψ X) (and_congr (Eq.congr_left (v167553.w933827 ψ)) (v167553.w471619 ψ X))

theorem w223398 : ext 0 ψ.v142131 N₀ = ext 1 ψ N₀ ∧ ext 1 ψ.v142131 N₀ = ext 0 ψ N₀ := by
  classical
  exact ⟨funext fun l => if_congr (exists_congr fun u => and_congr_right' (w710236 l u ▸ w317722 ψ _)) rfl rfl,
    funext fun l => if_congr (exists_congr fun u => and_congr_right' (w317722 ψ _)) rfl rfl⟩

theorem w778826.w856705 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) :
    w220534 0 c ψ.v142131 = w220534 1 c ψ ∧ w220534 1 c ψ.v142131 = w220534 0 c ψ ∧ w220534 1 c ψ none = w220534 0 c ψ none := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, ?_⟩
  · rw [w220534, ← w710236, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, w220534]
  · rw [w220534, ← w746939, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, w220534]
  · rw [w220534, w220534, ← H.v491926 hψ (w196333 _ _ _) (neg_ne_zero.2 one_ne_zero)]
    simp [w687034]

theorem w778826.w701426 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (12 * w220534 0 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) none) *
      w200429 1 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) N₀ (g • τ) =
    (p : ℂ) ^ (12 * w220534 0 c ψ none) * w200429 1 c ψ N₀ τ := by
  rw [← (H.w856705 hψ).2.2, ← (H.w856705 (hψ.left (w349017 g))).2.2, w200429, w200429, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← mul_add, ← mul_add]
  exact w137529 g (n := w220534 1 c ψ + ext 1 ψ N₀) (n' := w220534 1 c (v040221 p g.1 * ψ) + ext 1 (v040221 p g.1 * ψ) N₀) (fun l => by
    rw [Pi.add_apply, Pi.add_apply, H.w234425 hψ (w349017 g), w799802 (w349017 g)]) τ

theorem w824476 {T : ℂ} (hT : T ≠ 0) (n : w433119 p → ℕ) :
    T ^ (-w461127 n) = ∏ l, (T ^ ((p : ℤ) - w651081 l)) ^ n l := by
  have k : ∀ s : Finset (w433119 p), T ^ (-∑ l ∈ s, n l * ((w277434 (w582721 l) : ℤ) - p)) =
      ∏ l ∈ s, (T ^ ((p : ℤ) - w651081 l)) ^ n l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, zpow_add₀ hT, ih, ← zpow_natCast, ← _root_.zpow_mul,
        w914575]
      congr 2
      ring
  exact k _

theorem w114817 (n : w433119 p → ℕ) (τ : ℍ) : qParam p τ ^ (-w461127 n) * w659994 n τ =
    ∏ l, (qParam p τ ^ ((p : ℤ) - w651081 l) * w906365 l τ / ModularForm.discriminant τ) ^ n l := by
  rw [w824476 (qParam_ne_zero _), w659994, ← Finset.prod_mul_distrib]
  simp only [w436413, mul_div_assoc, mul_pow]

theorem w225529 {ι : Type} (s : Finset ι) {V : ι → PowerSeries (w012249 p)} {T : ℂ} {v : ι → ℂ}
    (h : ∀ i, HasSum (fun j => ((PowerSeries.coeff j (V i) : w012249 p) : ℂ) * T ^ j) (v i)) :
    HasSum (fun j => ((PowerSeries.coeff j (∏ i ∈ s, V i) : w012249 p) : ℂ) * T ^ j) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_single (f := fun j => ((PowerSeries.coeff j (1 : PowerSeries (w012249 p)) :
      w012249 p) : ℂ) * T ^ j) 0 fun j hj => by simp [PowerSeries.coeff_one, hj]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have a := (h i).summable.norm
    have b := ih.summable.norm
    have k := (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b, (h i).tsum_eq, ih.tsum_eq] at k
    convert k using 2 with j
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, MulMemClass.coe_mul]
    ring

theorem w155442 : ∃ V : (Option (ZMod p) → ℕ) → PowerSeries (w012249 p),
    (∀ n, IsUnit (PowerSeries.constantCoeff (V n)) ∧ ∀ τ : ℍ, HasSum (fun j =>
      ((PowerSeries.coeff j (V n) : w012249 p) : ℂ) * qParam p τ ^ j) (qParam p τ ^ (-w461127 n) * w659994 n τ)) ∧
    ∀ (σ : w012249 p ≃+* w012249 p) (s : ZMod p), s ≠ 0 → σ (w900210 p) = w900210 p ^ s.val →
      ∀ n n', (∀ l, n' (l.map (· * s)) = n l) → PowerSeries.map σ.toRingHom (V n) = V n' := by
  obtain ⟨V, h1, h2⟩ := w847671 (p := p)
  refine ⟨fun n => ∏ l, V l ^ n l, fun n => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ n n' h => ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun l => by rw [map_pow]; exact (h1 l).1.pow _
  · rw [w114817]
    exact w225529 _ fun l => by
      simpa only [Finset.prod_const, Finset.card_range] using w225529 (Finset.range (n l)) fun _ => (h1 l).2 τ
  · simp only
    rw [map_prod, ← (w513548 hs).prod_comp fun l => V l ^ n' l]
    simp only [map_pow, h2 σ s hs hσ, h, mul_comm s]

theorem w778826.w281331 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (τ : ℍ) :
    Complex.exp (24 * w693188 0 c ψ τ) * qParam p τ ^ w461127 (w220534 0 c ψ) =
      w659994 (w220534 0 c ψ) τ * (ModularForm.discriminant τ / qParam p τ ^ p) ^ c ψ 0 0 := by
  have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hE := div_ne_zero hΔ (pow_ne_zero p hT)
  rw [← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hT), ← _root_.zpow_neg, mul_comm _ (_ ^ (-_)), ← mul_assoc,
    w693188, w145180 _ (fun l => w220534 0 c ψ l) (c ψ 0 0)
    (fun l => H.w466530 hψ 0 l ▸ (dvd_mul_left _ _).trans ((H.2.2 ψ hψ).2.2.1 _ _)) fun x => ?_,
    w114817, zpow_sub₀ hE, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc',
    mul_div_right_comm, ← Finset.prod_div_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_natCast, ← div_pow, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  · simp only [H.w466530 hψ, ↓reduceIte, w805648]
    push_cast
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [if_pos ⟨ha, hb⟩, ha, hb]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [if_neg (fun h => hb h.2), ← H.v491926 hψ (w196333 _ _ _) hb]
        simp [ha, w516669, w687034]
    · rw [if_neg (fun h => ha h.1), ← H.v491926 hψ (w196333 _ _ _) ha]
      simp [ha, w516669, w824298, mul_div_cancel₀]

end w461327.E
