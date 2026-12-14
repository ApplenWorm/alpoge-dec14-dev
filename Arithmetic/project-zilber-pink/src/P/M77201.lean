import Mathlib
import P.M61624
import P.M82089
import P.M76645
import P.M78181
import P.M29294
import P.M19062

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace w581521.w608183
open Matrix

section w277144
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}

theorem w160569 {x : ι → K} {r s : ℝ} (h : v080436 v r x) (hs : r ≤ s) : v080436 v s x := fun i => (h i).trans hs
theorem w118238 {A : Matrix ι κ K} {r s : ℝ} (h : w779333 v r A) (hs : r ≤ s) : w779333 v s A :=
  fun i j => (h i j).trans hs
theorem w789418 {x : ι → K} {r : ℝ} (h : v080436 v r x) : v080436 v r (-x) := fun i => by
  rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i
theorem w266556 {x y : ι → K} {r : ℝ} (hx : v080436 v r x) (hy : v080436 v r y) : v080436 v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (w789418 hy)
theorem w272305 {A B : Matrix ι κ K} {r : ℝ} (ha : w779333 v r A) (hb : w779333 v r B) : w779333 v r (A - B) :=
  fun i => w266556 (ha i) (hb i)
theorem w540229 {c : K} {x : ι → K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : v080436 v r x) (h0 : 0 ≤ r) :
    v080436 v (ρ * r) (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul hc (h i) (v.ν.nonneg _) ((v.ν.nonneg _).trans hc)
theorem w829220 {c : K} {A : Matrix ι κ K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : w779333 v r A) (h0 : 0 ≤ r) :
    w779333 v (ρ * r) (c • A) := fun i => w540229 hc (h i) h0
theorem w330530 {α : Type} (s : Finset α) {f : α → ι → K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, v080436 v r (f a)) : v080436 v r (∑ a ∈ s, f a) := fun i => by
  rw [Finset.sum_apply]; exact v660036 s h0 fun a ha => h a ha i
theorem w777989 {α : Type} (s : Finset α) {f : α → Matrix ι κ K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, w779333 v r (f a)) : w779333 v r (∑ a ∈ s, f a) := fun i j => by
  rw [Matrix.sum_apply]; exact v660036 s h0 fun a ha => h a ha i j
theorem w708334 {r : ℝ} (h0 : 0 ≤ r) : v080436 v r (0 : ι → K) := fun i => by simpa using h0
end w277144

section w167904
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
theorem w385227 {A : w427199 n K} {R : ℝ} (h : w779333 v R (A - 1)) (hR : 1 ≤ R) : w779333 v R A := by
  have := (w118238 (w770000 (v := v) (n := n)) hR).add h
  rwa [add_sub_cancel] at this
theorem w668200 {α : Type} (s : Finset α) (M : α → w427199 n K) (y : w295602 n K) :
    (∑ a ∈ s, M a) *ᵥ y = ∑ a ∈ s, M a *ᵥ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]
theorem w892707 {T : GL (Fin n) K} {μ : K} (hμ : μ ≠ 0) {y : w295602 n K} (h : T.1 *ᵥ y = μ • y) :
    (T⁻¹).1 *ᵥ y = μ⁻¹ • y := by
  have e := congrArg ((T⁻¹).1 *ᵥ ·) h
  simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_smul] at e
  calc (T⁻¹).1 *ᵥ y = μ⁻¹ • (μ • (T⁻¹).1 *ᵥ y) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • y := by rw [← e]
end w167904

section w417914
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {x : w295602 n K} {π : ℤ → w427199 n K}

theorem w659277 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0) :
    ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j = 1 := w508520 w512847 fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [w668200, one_mulVec]
  simp only [hπ _ i y hy]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem w125654 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {T : w427199 n K} {f : ℤ → K} (hT : ∀ i, ∀ y ∈ wt L x i, T *ᵥ y = f i • y) :
    T = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, f j • π j := w508520 w512847 fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [hT i y hy, w668200]
  simp only [Matrix.smul_mulVec, hπ _ i y hy, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem w644133 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    (j : ℤ) (z : w295602 n K) : π j *ᵥ z ∈ wt L x j := by
  have hk : ⊤ ≤ (wt L x j).comap (π j).mulVecLin := by
    unfold w873665 at w512847
    rw [← w512847]
    refine iSup₂_le fun i _ y hy => ?_
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hπ j i y hy]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _
  exact hk Submodule.mem_top

theorem w191561 (hπ : ∀ j i (y : w295602 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {i j : ℤ} (hij : i < j) {z : w295602 n K} (hz : z ∈ lo L x i) : π j *ᵥ z = 0 := by
  have hk : lo L x i ≤ LinearMap.ker (π j).mulVecLin := by
    refine iSup₂_le fun i' hi' y hy => ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hπ j i' y hy, if_neg (by omega)]
  exact hk hz

theorem w013866 {i j : ℤ} (h : j ≤ i) : wt L x j ≤ lo L x i := le_iSup₂_of_le j h le_rfl
end w417914

section w894522
variable {l : ℕ} [Fact l.Prime]

theorem w315836 (q : ℚ_[l]) : (w972854 l).ν q = ‖q‖ := rfl

theorem w678097 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem w204446 (k : ℤ) : (w972854 l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := by
  rw [w315836, norm_zpow, Padic.norm_p, _root_.inv_zpow']

theorem w849390 {k m : ℤ} (h : -k ≤ m) : (w972854 l).ν ((l : ℚ_[l]) ^ k) ≤ (l : ℝ) ^ m := by
  rw [w204446]; exact _root_.zpow_le_zpow_right₀ w678097 h
end w894522

section w020371
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {x : w295602 n ℚ_[l]} {π : ℤ → w427199 n ℚ_[l]}

theorem w828529 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {t : w872068 n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    t.1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j ∧
    (t⁻¹).1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ (-((a : ℤ) * j)) • π j := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨w125654 w512847 hπ ht, w125654 w512847 hπ fun i y hy => ?_⟩
  rw [w892707 (_root_.zpow_ne_zero _ hl) (ht i y hy), ← _root_.zpow_neg]

theorem w763077 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (w429795 : ∀ j, w779333 (w972854 l) B (π j))
    {a : ℕ} {t : w872068 n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    w779333 (w972854 l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) t.1 ∧ w779333 (w972854 l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) (t⁻¹).1 := by
  obtain ⟨e1, e2⟩ := w828529 w512847 hπ ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [e1]
    refine w777989 _ h0 fun j hj => w829220 (w849390 ?_) (w429795 j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith
  · rw [e2]
    refine w777989 _ h0 fun j hj => w829220 (w849390 ?_) (w429795 j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith

theorem w515442 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (w429795 : ∀ j, w779333 (w972854 l) B (π j))
    {a : ℕ} {t k : w872068 n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hk : w779333 (w972854 l) 1 k.1) (hk' : w779333 (w972854 l) 1 (k⁻¹).1) :
    w488775 (w972854 l) (((l : ℝ) ^ (2 * (a : ℤ)) * B) * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * B)) (t⁻¹ * k * t) := by
  obtain ⟨w320200, bt'⟩ := w763077 w512847 hπ hB w429795 ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (bt'.mul hk h0 zero_le_one).mul w320200 (by positivity) h0
  · have e : (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t := by group
    rw [e, Units.val_mul, Units.val_mul]
    exact (bt'.mul hk' h0 zero_le_one).mul w320200 (by positivity) h0
end w020371

section w591961
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]

theorem w176686 {g : w427199 n K} (hg : w581521.L.w954675 L g) {x y : w295602 n K} {i : ℤ} (hy : y ∈ wt L x i) :
    g *ᵥ y ∈ wt L (g *ᵥ x) i := by
  rw [w188363] at hy ⊢
  have e := congrArg (· *ᵥ y) (hg x)
  simp only [← mulVec_mulVec, hy, mulVec_smul] at e
  exact e.symm

theorem w656934 {g : w427199 n K} (hg : w581521.L.w954675 L g) {x y : w295602 n K} {i : ℤ} (hy : y ∈ lo L x i) :
    g *ᵥ y ∈ lo L (g *ᵥ x) i := by
  have hk : lo L x i ≤ (lo L (g *ᵥ x) i).comap g.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact w013866 (L := L) hj (w176686 hg hz)
  exact hk hy

theorem w661008 {g : GL (Fin n) K} (hg : w581521.L.w954675 L g.1) {x : w295602 n K} {c : ℕ} (w512847 : w873665 L c x) :
    w873665 L c (g.1 *ᵥ x) := by
  unfold w873665 at w512847 ⊢
  have hk : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L x i) ≤
      (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ x) i).comap g.1.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ x) i) j hj le_rfl
        (w176686 hg hz)
  rw [w512847] at hk
  refine eq_top_iff.2 fun z _ => ?_
  have := hk (Submodule.mem_top (x := (g⁻¹).1 *ᵥ z))
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at this

theorem w068985 {g : GL (Fin n) K} {P Q : Submodule K (w295602 n K)} (h : ∀ y ∈ P, g.1 *ᵥ y ∈ Q) :
    Module.finrank K P ≤ Module.finrank K Q := by
  have inj : Function.Injective g.1.mulVecLin := fun y z e => by
    have := congrArg ((g⁻¹).1 *ᵥ ·) e
    simpa [Matrix.mulVecLin_apply, mulVec_mulVec] using this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj P)]
  exact Submodule.finrank_mono fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    exact h y hy
end w591961

section w293729
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {x : w295602 n ℚ_[l]} {π : ℤ → w427199 n ℚ_[l]}

theorem w896848 {α : Type} (s : Finset α) (M : w427199 n ℚ_[l]) (f : α → w295602 n ℚ_[l]) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem w076812 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {T : w872068 n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) (j : ℤ) :
    π j * T.1 = (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j := w508520 w512847 fun i _ y hy => by
  rw [← mulVec_mulVec, hT i y hy, mulVec_smul, Matrix.smul_mulVec, hπ j i y hy]
  split_ifs with h
  · rw [h]
  · simp

theorem w983428 (w512847 : w873665 L 2 x) (hπ : ∀ j i (y : w295602 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (w429795 : ∀ j, w779333 (w972854 l) B (π j))
    {a : ℕ} {T κ w219224 : w872068 n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hκ : w779333 (w972854 l) 1 κ.1) {V : Submodule ℚ_[l] (w295602 n ℚ_[l])}
    (w058584 : ∀ z ∈ V, w219224.1 *ᵥ z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z)
    (hkk' : w779333 (w972854 l) 1 (w219224⁻¹).1) (w774620 : ∀ z ∈ V, (w219224⁻¹).1 *ᵥ z ∈ V)
    (hlo : ∀ i, ∀ z ∈ lo L (w219224.1 *ᵥ x) i, (w219224⁻¹).1 *ᵥ z ∈ lo L x i)
    (hr1 : (l : ℝ) ^ (-(a : ℤ)) * (B * B) ≤ 1) (i : ℤ) :
    w623087 (w972854 l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B)) (V ⊓ lo L (w219224.1 *ᵥ x) i) (lo L x i) := by
  intro z hz σ hσ w305231
  obtain ⟨hzV, w147078⟩ := Submodule.mem_inf.1 hz
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = (w219224⁻¹).1 *ᵥ z := ⟨_, rfl⟩
  have w664134 : z₀ ∈ V := hz₀ ▸ w774620 z hzV
  have w956408 : z₀ ∈ lo L x i := hz₀ ▸ hlo i z w147078
  have w285109 : v080436 (w972854 l) σ z₀ := by
    have := hkk'.v821038 w305231 zero_le_one hσ
    rw [one_mul] at this
    rw [hz₀]; exact this
  have w808970 : z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z₀ := by
    rw [← w058584 z₀ w664134, hz₀, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hres : ∀ w : w295602 n ℚ_[l], w = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j *ᵥ w := fun w => by
    rw [← w668200, w659277 w512847 hπ, one_mulVec]
  have hw : (T⁻¹).1 *ᵥ z₀ = ∑ j' ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i),
      (l : ℚ_[l]) ^ (-((a : ℤ) * j')) • (π j' *ᵥ z₀) := by
    rw [(w828529 w512847 hπ hT).2, w668200]
    simp only [Matrix.smul_mulVec]
    refine (Finset.sum_filter_of_ne fun j' _ w713276 => ?_).symm
    by_contra h
    exact w713276 (by rw [w191561 hπ (not_le.1 h) w956408, smul_zero])
  have w220495 : ∀ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun j => ¬ j ≤ i),
      v080436 (w972854 l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ) (π j *ᵥ z) := fun j hj => by
    have hji : i < j := not_le.1 (Finset.mem_filter.1 hj).2
    rw [w808970, mulVec_mulVec _ (π j) T.1, w076812 w512847 hπ hT j, Matrix.smul_mulVec, hw, w896848, w896848,
      Finset.smul_sum]
    refine w330530 _ (by positivity) fun j' hj' => ?_
    have w200045 : j' ≤ i := (Finset.mem_filter.1 hj').2
    rw [mulVec_smul, mulVec_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)]
    have w573381 : v080436 (w972854 l) (B * (1 * (B * σ))) (π j *ᵥ κ.1 *ᵥ π j' *ᵥ z₀) :=
      (w429795 j).v821038 (hκ.v821038 ((w429795 j').v821038 w285109 hB hσ) zero_le_one (by positivity)) hB (by positivity)
    refine w160569 (w540229 (w849390 (m := -(a : ℤ)) ?_) w573381 (by positivity)) (le_of_eq (by ring))
    nlinarith
  have hd : v080436 (w972854 l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ)
      (z - ∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z) := by
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-2 : ℤ) 2) (· ≤ i) (fun j => π j *ᵥ z)
    rw [← hres z] at h2
    rw [sub_eq_iff_eq_add.2 (h2.symm.trans (add_comm _ _))]
    exact w330530 _ (by positivity) w220495
  refine ⟨∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z, ?_, ?_, hd⟩
  · exact Submodule.sum_mem _ fun j hj => w013866 (Finset.mem_filter.1 hj).2 (w644133 w512847 hπ j z)
  · have := w266556 w305231 (w160569 hd (mul_le_of_le_one_left hσ hr1))
    simpa using this
end w293729

section w541292
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]

theorem w105574 {x y : w295602 n K} {i : ℤ} (hy : y ∈ wt L x i) : y ∈ wt L (-x) (-i) := by
  rw [w188363] at hy ⊢
  rw [w581521.L.w846479, neg_mulVec, hy, Int.cast_neg, neg_smul]

theorem w035298 {x : w295602 n K} {c : ℕ} (w512847 : w873665 L c x) : w873665 L c (-x) := by
  unfold w873665 at w512847 ⊢
  rw [eq_top_iff, ← w512847]
  refine iSup₂_le fun i hi y hy => ?_
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (-x) i) (-i)
    ⟨by linarith [hi.2], by linarith [hi.1]⟩ le_rfl (w105574 hy)

theorem w648229 {e : w427199 n K} (he : e * e = e) {z : w295602 n K} : z ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ z = z :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, Matrix.mulVecLin_apply, mulVec_mulVec, he], fun h => ⟨z, h⟩⟩

theorem w966234 {v : Val K} {c : ℕ} {V : Submodule K (w295602 n K)} {h : w295602 n K} {r r' : ℝ}
    {u P : GL (Fin n) K}
    (hex : ∀ y g (k : GL (Fin n) K), w213904 L y g → w581521.L.w954675 L k.1 → w213904 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hP : w581521.L.w954675 L P.1) (w161318 : ∀ y ∈ V ⊓ lo L (-h) (-1), P.1 *ᵥ y ∈ V ⊓ lo L (-h) (-1))
    (w895930 : ∀ y ∈ V ⊓ lo L (-h) (-1), v080436 v r y → v080436 v r' (P.1 *ᵥ y)) (hu : w265173 L v c V h r u) :
    w265173 L v c V h r' (P * u * P⁻¹) := by
  obtain ⟨s, hl, rfl, hs⟩ := hu
  refine ⟨s.map (fun g => P * g * P⁻¹), by simpa using hl, ?_, ?_⟩
  · clear hs hl
    induction s with
    | nil => simp
    | cons g s ih => simp only [List.map_cons, List.prod_cons, ← ih]; group
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨y, hy, hyr, hyg⟩ := hs g hg
    exact ⟨P.1 *ᵥ y, w161318 y hy, w895930 y hy hyr, hex y g P hyg hP⟩
end w541292

section w088893
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n} {x : w295602 n ℚ_[l]} {π : ℤ → w427199 n ℚ_[l]}

theorem w090629 (w512847 : w873665 L 2 x)
    (hπ : ∀ j i (y : w295602 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (w429795 : ∀ j, w779333 (w972854 l) B (π j))
    {a : ℕ} {T : w872068 n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    {z : w295602 n ℚ_[l]} (hz : z ∈ lo L x 0) {σ : ℝ} (hσ : 0 ≤ σ) (w305231 : v080436 (w972854 l) σ z) :
    v080436 (w972854 l) (B * σ) ((T⁻¹).1 *ᵥ z) := by
  rw [(w828529 w512847 hπ hT).2, w668200]
  refine w330530 _ (mul_nonneg hB hσ) fun j _ => ?_
  rw [Matrix.smul_mulVec]
  by_cases hj0 : j ≤ 0
  · have := w540229 (w849390 (k := -((a : ℤ) * j)) (m := 0) (by nlinarith))
      ((w429795 j).v821038 w305231 hB hσ) (mul_nonneg hB hσ)
    rwa [_root_.zpow_zero, one_mul] at this
  · rw [w191561 hπ (not_le.1 hj0) hz, smul_zero]; exact w708334 (mul_nonneg hB hσ)
end w088893


section w501380
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K]

theorem w848465 {v : Val K} {c : ℕ} {b b' : ℝ} (h : v364617 L v c b) (hb : b ≤ b') : v364617 L v c b' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hb (v.ν.nonneg _))⟩

theorem w849885 {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A B : w427199 n K} (ha : w779333 v (b ^ p) A)
    (hb' : w779333 v (b ^ q) B) : w779333 v (b ^ (p + q)) (A * B) := by
  rw [pow_add]; exact ha.mul hb' (pow_nonneg hb _) (pow_nonneg hb _)

theorem w391011 {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A : w427199 n K} {y : w295602 n K} (ha : w779333 v (b ^ p) A)
    (hy : v080436 v (b ^ q) y) : v080436 v (b ^ (p + q)) (A *ᵥ y) := by
  rw [pow_add]; exact ha.v821038 hy (pow_nonneg hb _) (pow_nonneg hb _)

theorem w488665 {v : Val K} {b : ℝ} (hb : 1 ≤ b) {p q : ℕ} (h : p ≤ q) {A : w427199 n K} (ha : w779333 v (b ^ p) A) :
    w779333 v (b ^ q) A := w118238 ha (pow_le_pow_right₀ hb h)

theorem w987680 (b : ℝ) (e C : ℕ) : (b ^ e) ^ C * b ^ e = b ^ (e * C + e) := by rw [pow_add, pow_mul]

theorem w680626 {e A : w427199 n K} (h : e * A = A * e) {z : w295602 n K} (hz : e *ᵥ z = z) :
    e *ᵥ (A *ᵥ z) = A *ᵥ z := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hz]

theorem w108851 {A : w427199 n K} {V : Submodule K (w295602 n K)} (h : V.map A.mulVecLin = V) {y : w295602 n K} (hy : y ∈ V) :
    A *ᵥ y ∈ V := by
  rw [← h]; exact Submodule.mem_map.2 ⟨y, hy, rfl⟩

variable [CharZero K]

theorem w187171 {x : w295602 n K} {c c' : ℕ} (w512847 : w873665 L c x) (h : c ≤ c') : w873665 L c' x := by
  unfold w873665 at w512847 ⊢
  rw [eq_top_iff, ← w512847]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem w275695 {x y : w295602 n K} {i : ℤ} {M : w427199 n K} (hM : ad L K x * M = M * ad L K x) (hy : y ∈ wt L x i) :
    M *ᵥ y ∈ wt L x i := by
  rw [w188363] at hy ⊢
  rw [mulVec_mulVec, hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem w238622 {e : w427199 n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) :
    Lie.Sub L (LinearMap.range e.mulVecLin) := fun x hx y hy => by
  rw [w648229 he] at hx hy ⊢
  show e *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ y
  rw [mulVec_mulVec, ← hc x hx, ← mulVec_mulVec, hy]

theorem w543856 {e : w427199 n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → (ad L K a * e = 0 → a = 0)) :
    ∀ a ∈ LinearMap.range e.mulVecLin, (∀ y ∈ LinearMap.range e.mulVecLin, ad L K a *ᵥ y = 0) → a = 0 :=
  fun a ha h => hc a ((w648229 he).1 ha) (w755882 fun z => by
    rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩)
end w501380

def w008407 (w929030 w685684 : ℕ) : ℕ := (w929030 + 1) * w685684 + ((w929030 + 1) * w685684 + (w929030 + 1))
def w695599 (w661683 w929030 w685684 : ℕ) : ℕ := (w661683 + (w929030 + 1)) * w685684 + (w661683 + (w929030 + 1))
def w089912 (w661683 w929030 w685684 : ℕ) : ℕ := w008407 w929030 w685684 + (w695599 w661683 w929030 w685684 + 1)
def w872396 (w661683 w929030 w685684 : ℕ) : ℕ := w089912 w661683 w929030 w685684 * w685684 + w089912 w661683 w929030 w685684
def w301246 (w661683 w929030 w685684 : ℕ) : ℕ := w872396 w661683 w929030 w685684 * w685684 + w872396 w661683 w929030 w685684
def w773690 (w661683 w929030 w685684 : ℕ) : ℕ := w301246 w661683 w929030 w685684 + w695599 w661683 w929030 w685684 + w008407 w929030 w685684

theorem w668917 (fb : w920562) (w663158 : w981869) (w217802 : w643235) : w851379 := by
  intro c
  obtain ⟨w661683, w868705⟩ := w214379 c
  obtain ⟨w929030, hCF⟩ := fb c
  obtain ⟨w685684, w768911⟩ := w663158 c
  obtain ⟨w110973, hCE⟩ := w217802 c
  refine ⟨0, fun C _ => ⟨4 * (w929030 + 2 * w661683) + 2 * w661683 + w773690 w661683 w929030 w685684, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg w112245 hκ
  obtain ⟨T, w416322⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, w416322] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← w416322]; exact d.tt.2.2
  have w449538 : T ∈ G L ℚ_[l] := by rw [← w416322, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, w700477⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have w112801 : v364617 L (w972854 l) c b := by rw [← w700477]; exact d.ok.1
  have hb1 : 1 ≤ b := w812994 L (w972854 l) w112801
  have w055743 : 0 ≤ b := zero_le_one.trans hb1
  have w239942 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.w319400.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.w084346
  have w009678 : 2 ≤ c := by have := w112801.1; omega
  have hZc : w873665 L c d.x := w187171 hZ2 w009678
  have hxb : v080436 (w972854 l) b d.x := by rw [← w700477]; exact d.w236842.1 d.x (by simp)
  have w329088 : ∀ j : ℤ, ∃ π : w427199 n ℚ_[l], w779333 (w972854 l) (b ^ w661683) π ∧
      ∀ i (y : w295602 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, w146873, hπ⟩ := w868705 n L ℚ_[l] (w972854 l) b w112801 d.x hZc hxb {j}
    refine ⟨π, w146873, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π w429795 hπ using w329088
  have hB0 : 0 ≤ b ^ w661683 := pow_nonneg w055743 w661683
  have hx0 : d.x ∈ wt L d.x 0 := by rw [w188363, w581521.L.w567354]; simp
  have w318454 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have w323643 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← w318454]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have w859001 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.w319400.2.2 d.x hex).1
  have w706548 : d.e * T.1 = T.1 * d.e := w508520 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (w275695 w859001 hy)]
  have w109140 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right w706548).eq
  have w307727 : k ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have w009056 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 w307727).1
  obtain ⟨⟨w578897, w370123⟩, ⟨w215903, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 w307727).2
  have w860707 : (k : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have w759457 : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 w860707 _ (by simp)
  have w958288 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right w759457).eq
  have w121855 : w581521.L.w954675 L k.1 := w009056.1.1
  have w607868 : w581521.L.w954675 L (k⁻¹).1 := w009056.1.2
  have w010802 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ w678097)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, w112245]
  have w213021 : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (w680626 w759457 (w680626 w706548 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨w169478, -⟩, ⟨w153385, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, w165578⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have w108657 : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← w165578]; exact w648229 he
  have hVs : Lie.Sub L V := by rw [← w165578]; exact w238622 he fun a ha => (ty.w319400.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← w165578]; exact w543856 he fun a ha => (ty.w319400.2.2 a ha).2
  have hxV : d.x ∈ V := (w108657 _).2 hex
  by_cases w387345 : a ≤ (w929030 + 2 * w661683) * β
  · have hs := w515442 hZ2 hπ hB0 w429795 hT w578897 w215903
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683) ≤
        (l : ℝ) ^ ((4 * (w929030 + 2 * w661683) + 2 * w661683 + w773690 w661683 w929030 w685684) * β) := by
      rw [hz, ← w700477, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ w678097 (by nlinarith [w387345, Nat.zero_le (w773690 w661683 w929030 w685684 * β)])
    exact ⟨w118238 hs.1 hle, w118238 hs.2 hle⟩
  have hlg : (w929030 + 2 * w661683) * β < a := not_le.1 w387345
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ w661683 * b ^ w661683) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have w917417 : b ^ w929030 * (b ^ w661683 * b ^ w661683) = (l : ℝ) ^ ((w929030 + 2 * w661683) * β) := by
    rw [← w700477, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ w929030 * r < 1 := by
    have e1 : b ^ w929030 * r = (l : ℝ) ^ ((w929030 + 2 * w661683) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← w917417, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ w239942 hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have w184298 : k.1 *ᵥ d.x ∈ V := (w108657 _).2 (w680626 w759457 hex)
  have w806963 : w873665 L c (k.1 *ᵥ d.x) := w661008 w121855 hZc
  have w601319 : v080436 (w972854 l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := w370123.v821038 hxb (abs_nonneg _) w055743
    rw [sub_mulVec, one_mulVec] at h1
    exact w160569 h1 (mul_le_of_le_one_left w055743 w010802)
  have w058584 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [w213021 _ (w680626 w109140 ((w108657 z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have w774620 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (w108657 _).2 (w680626 w958288 ((w108657 z).1 hz))
  have w005740 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := w656934 w607868 hz; rwa [w005740] at this
  have w752278 : ∀ i, w623087 (w972854 l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, w068985 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(w108657 _).2 (w680626 w759457 ((w108657 y).1 (Submodule.mem_inf.1 hy).1)), w656934 w121855 (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := w983428 hZ2 hπ hB0 w429795 hT w169478 w058584 w215903 w774620 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (w972854 l) b w112801 V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc w806963 w184298 w601319 hρ w752278
  have w489760 : b ≤ b ^ (w929030 + 1) := le_self_pow₀ hb1 (by omega)
  have w401770 : 0 ≤ b ^ w929030 * r := mul_nonneg (pow_nonneg w055743 _) hr0
  have w833284 : b ^ w929030 * r ≤ b ^ (w929030 + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have w104329 : w873665 L c (-d.x) := w035298 hZc
  have w564954 : v080436 (w972854 l) b (-d.x) := w789418 hxb
  have w932758 : -d.x ∈ V := V.neg_mem hxV
  have w721042 := (w768911 n L ℚ_[l] (w972854 l) (b ^ (w929030 + 1)) (w848465 w112801 w489760) V d.x (b ^ w929030 * r) hZc
    (w160569 hxb w489760) hVs hxV w401770 w833284).2
  obtain ⟨w933080, w108786, w457044, huV, w908263, -⟩ := w721042 u hu
  obtain ⟨-, w122337, -, -, -, -⟩ := w721042 u⁻¹ w457044
  rw [← pow_succ] at hu'
  have w525757 := (w768911 n L ℚ_[l] (w972854 l) (b ^ (w929030 + 1)) (w848465 w112801 w489760) V (-d.x) (b ^ (w929030 + 1)) w104329
    (w160569 w564954 w489760) hVs w932758 (pow_nonneg w055743 _) le_rfl).2
  obtain ⟨w280512, w601233, w014532, w486781, -, -⟩ := w525757 u' hu'
  obtain ⟨-, w226684, -, -, -, -⟩ := w525757 u'⁻¹ w014532
  have hu1 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684)) u.1 := w385227 (w118238 w108786 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg w055743 _) _) hρ.le)) (one_le_pow₀ hb1)
  have w826580 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684)) (u⁻¹).1 := w385227 (w118238 w122337 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg w055743 _) _) hρ.le)) (one_le_pow₀ hb1)
  have w257856 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684 + (w929030 + 1))) u'.1 :=
    w385227 (by rw [← w987680 b (w929030 + 1) w685684]; exact w601233) (one_le_pow₀ hb1)
  have w659369 : w779333 (w972854 l) (b ^ ((w929030 + 1) * w685684 + (w929030 + 1))) (u'⁻¹).1 :=
    w385227 (by rw [← w987680 b (w929030 + 1) w685684]; exact w226684) (one_le_pow₀ hb1)
  have w532320 : w779333 (w972854 l) (b ^ 0) k.1 := by rw [pow_zero]; exact w578897
  have w037248 : w779333 (w972854 l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact w215903
  obtain ⟨m, w424745⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have w690464 := (hCE n L ℚ_[l] (w972854 l) b w112801).1
  have w763151 : m ∈ G L ℚ_[l] := by rw [w424745]; exact mul_mem (inv_mem (mul_mem (w690464 w933080) (w690464 w280512))) w009056
  have w701725 : w581521.L.w954675 L m.1 := w763151.1.1
  have w978027 : m.1 *ᵥ d.x = d.x := by
    rw [w424745, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (w508520 hZ2 fun i _ y hy => by
    have w508645 : m.1 *ᵥ y ∈ wt L d.x i := by have := w176686 w701725 hy; rwa [w978027] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ w508645, mulVec_smul])
  have hk' : k = u * u' * m := by rw [w424745, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [w424745]; group
  have hm1 : w779333 (w972854 l) (b ^ w008407 w929030 w685684) m.1 := by
    rw [w424745, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact w488665 hb1 (le_of_eq (by unfold w008407; ring))
      (w849885 w055743 (w849885 w055743 w659369 w826580) w532320)
  have w793040 : w779333 (w972854 l) (b ^ w008407 w929030 w685684) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact w488665 hb1 (le_of_eq (by unfold w008407; ring))
      (w849885 w055743 w037248 (w849885 w055743 hu1 w257856))
  have w676805 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact w774620 _ (w108851 huV (w108851 w486781 hy))
  have w647923 := (hCE n L ℚ_[l] (w972854 l) b w112801).2.1
  have w731784 : w581521.L.w954675 L (T⁻¹).1 := w449538.1.2
  have w998656 : ∀ (h : w295602 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(w108657 _).2 (w680626 w109140 ((w108657 y).1 (Submodule.mem_inf.1 hy).1)),
      by have := w656934 w731784 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have w057820 : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, w323643]
  have hU' : w265173 L (w972854 l) c V (-d.x) (b ^ (w661683 + (w929030 + 1))) (T⁻¹ * u' * T) := by
    have := w966234 (P := T⁻¹) (r' := b ^ (w661683 + (w929030 + 1))) w647923 w731784 (by rw [neg_neg]; exact w998656 d.x (-1) w323643)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact w090629 hZ2 hπ hB0 w429795 hT
          (w759414 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg w055743 _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have w802162 := w763077 hZ2 hπ hB0 w429795 hT
  have hU : w265173 L (w972854 l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683 * (b ^ w929030 * r)) (T⁻¹ * u * T) := by
    have := w966234 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ w661683 * (b ^ w929030 * r)) w647923 w731784 (w998656 (-d.x) (-1) w057820)
      (fun y _ hyr => w802162.2.v821038 hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) w401770) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (w661683 + (w929030 + 1)) := le_self_pow₀ hb1 (by omega)
  have w315701 := (w768911 n L ℚ_[l] (w972854 l) (b ^ (w661683 + (w929030 + 1))) (w848465 w112801 hb2) V (-d.x) (b ^ (w661683 + (w929030 + 1))) w104329
    (w160569 w564954 hb2) hVs w932758 (pow_nonneg w055743 _) le_rfl).2
  obtain ⟨-, w621273, w820639, -, -, -⟩ := w315701 _ hU'
  obtain ⟨-, w624094, -, w873185, -, -⟩ := w315701 _ w820639
  have hV1 : w779333 (w972854 l) (b ^ w695599 w661683 w929030 w685684) (T⁻¹ * u' * T).1 :=
    w385227 (by rw [w695599, ← w987680]; exact w621273) (one_le_pow₀ hb1)
  have hV1' : w779333 (w972854 l) (b ^ w695599 w661683 w929030 w685684) (T⁻¹ * u' * T)⁻¹.1 :=
    w385227 (by rw [w695599, ← w987680]; exact w624094) (one_le_pow₀ hb1)
  obtain ⟨w454046, w721472⟩ : ∃ w454046, w454046 = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : v080436 (w972854 l) (b ^ w089912 w661683 w929030 w685684) w454046 := by
    rw [w721472]; exact w391011 w055743 w793040 (w391011 w055743 hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ w454046 = w454046 := (w108657 _).1 (by rw [w721472]; exact w676805 _ (w108851 w873185 hxV))
  have w494636 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ w454046 := by
    rw [w213021 w454046 hwV, w721472]
    conv_lhs => rw [w494636]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have w457901 : b ≤ b ^ w089912 w661683 w929030 w685684 := le_self_pow₀ hb1 (by unfold w089912; positivity)
  have w027313 : v080436 (w972854 l) (b ^ w089912 w661683 w929030 w685684) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := w169478.v821038 hwb zero_le_one (pow_nonneg w055743 _); rwa [one_mul] at this
  have w849155 : v080436 (w972854 l) (b ^ w089912 w661683 w929030 w685684) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    w266556 w027313 (w160569 hxb w457901)
  have w024270 : d.x ∈ lo L (-d.x) 0 := w013866 le_rfl (by simpa using w105574 hx0)
  have w270048 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, w323643]; simp only [Units.val_mul, ← mulVec_mulVec, w318454]
  have w404960 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [w270048]
    refine w998656 (-d.x) (-1) w057820 _ (Submodule.mem_inf.2 ⟨V.sub_mem (w108851 huV hxV) hxV, ?_⟩)
    have := w908263 0 d.x w024270; rwa [zero_sub] at this
  have w015004 := w768911 n L ℚ_[l] (w972854 l) (b ^ w089912 w661683 w929030 w685684) (w848465 w112801 w457901) V d.x (b ^ w089912 w661683 w929030 w685684) hZc
    (w160569 hxb w457901) hVs hxV (pow_nonneg w055743 _) le_rfl
  obtain ⟨ũ, w295161, w129813⟩ := w015004.1 _ w404960 w849155
  rw [w987680] at w295161
  have w604278 : b ≤ b ^ w872396 w661683 w929030 w685684 :=
    w457901.trans (pow_le_pow_right₀ hb1 (by unfold w872396; exact Nat.le_add_left _ _))
  have w531711 := (w768911 n L ℚ_[l] (w972854 l) (b ^ w872396 w661683 w929030 w685684) (w848465 w112801 w604278) V d.x (b ^ w872396 w661683 w929030 w685684) hZc
    (w160569 hxb w604278) hVs hxV (pow_nonneg w055743 _) le_rfl).2
  obtain ⟨-, w298839, w483257, -, -, w975298⟩ := w531711 ũ w295161
  obtain ⟨-, w253703, -, -, -, -⟩ := w531711 ũ⁻¹ w483257
  have w589945 : ũ = T⁻¹ * u * T := w975298 _ _ hU (by rw [w129813, add_sub_cancel])
  have w492985 : w779333 (w972854 l) (b ^ w301246 w661683 w929030 w685684) (T⁻¹ * u * T).1 :=
    w385227 (by rw [← w589945, w301246, ← w987680]; exact w298839) (one_le_pow₀ hb1)
  have hUU' : w779333 (w972854 l) (b ^ w301246 w661683 w929030 w685684) (T⁻¹ * u * T)⁻¹.1 :=
    w385227 (by rw [← w589945, w301246, ← w987680]; exact w253703) (one_le_pow₀ hb1)
  have hfin : b ^ w773690 w661683 w929030 w685684 ≤ (l : ℝ) ^ ((4 * (w929030 + 2 * w661683) + 2 * w661683 + w773690 w661683 w929030 w685684) * β) := by
    rw [← w700477, ← pow_mul]
    exact pow_le_pow_right₀ w678097 (by nlinarith [Nat.zero_le ((4 * (w929030 + 2 * w661683) + 2 * w661683) * β)])
  rw [heq]
  refine ⟨w118238 ?_ hfin, w118238 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact w849885 w055743 (w849885 w055743 w492985 hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact w488665 hb1 (le_of_eq (by unfold w773690; ring)) (w849885 w055743 (w849885 w055743 w793040 hV1') hUU')

theorem w307761 : w851379 := w668917 w453968 w897762 w014201

end w581521.w608183
