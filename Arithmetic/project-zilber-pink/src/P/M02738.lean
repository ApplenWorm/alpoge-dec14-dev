import P.M72494

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w933198

variable {p : ℕ} [Fact p.Prime]

theorem w445453 : Countable (w080701.w702044 p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (w080701.w702044 p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem w980481 {σ : Type} [Fintype σ] [DecidableEq σ] : w012146 (1 : Matrix σ σ (v608917 p)) := by
  rw [w012146, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : v608917 p => x.coeff 0), Finset.sum_apply] using h

theorem w837729 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (v608917 p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : v608917 p) (hw : w012146 w) : w012146 (w470101 α γ t w) := by
  rw [w012146, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (w470101 α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [w470101, w771942, WittVector.add_coeff_zero, apply_ite (fun x : v608917 p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem w842319 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (v608917 p)) (α γ : σ) (t : v608917 p) :
    w470101 α γ t (1 : Matrix σ σ (v608917 p)) * w = w470101 α γ t w := by
  ext x l
  simp [w470101, w771942, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem w161759 {K : Type} [Field K] [Infinite K] {Λ : w904492.w143928 K} {M N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c : w904492.w628217 Λ M) :
    (c.hom φ hφ).v593690 ≤ c.v593690 :=
  MeasureTheory.lintegral_mono fun a => w904492.w775528.w642733 φ hφ (c.step a)

def w041104 {X : Type} [Zero X] (y : w080701.w702044 p → X) (v : OnePoint (w080701.w702044 p)) : X := v.elim 0 y

theorem w999721 {M : w322504.{0} (w080701.w702044 p)} (T : Finset (w080701.w702044 p)) (hT : T.Nonempty)
    (y : w080701.w702044 p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, w225675 (y t) = r)
    {c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) M} (hc : c.w106031) (w375690 : c.v201174 ≤ D) (hn : w225675 c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ w904492.w628217.v748064 (t : OnePoint (w080701.w702044 p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • w080701.v090231 p (T.map ⟨((↑) : w080701.w702044 p → OnePoint (w080701.w702044 p)),
      OnePoint.coe_injective⟩) (w041104 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : w080701.w702044 p → OnePoint (w080701.w702044 p)), OnePoint.coe_injective⟩
  set h := w080701.v090231 p N (w041104 y)
  have H := w080701.w518792 p N (w041104 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) M,
      w904492.w628217.w943908 N (w041104 y) ξ = ∑ t ∈ T, w904492.w628217.v748064 (t : OnePoint (w080701.w702044 p)) (y t) ξ - ξ.v201174 := fun ξ => by
    simp only [w904492.w628217.w943908, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ w530770 c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : w225675 h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have w038678 : ∀ t ∈ T, w904492.w628217.v748064 (t : OnePoint (w080701.w702044 p)) (y t) h ≤ r * w225675 h := fun t ht => by
      have l := w904492.w628217.w887848 h (t : OnePoint (w080701.w702044 p)) (y t) 0
      rw [w904492.w628217.w831344, show dist (y t) 0 = w225675 (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum w038678
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have w879383 : 0 ≤ h.v201174 := ENNReal.toReal_nonneg
    have n0 := w603083 h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : w225675 u ≤ r := by
    rw [w889675, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have w542239 : w530770 c u = (T.card : ℝ)⁻¹ * w530770 c h := by
    rw [w044525, w126598, NNReal.coe_inv, NNReal.coe_natCast, w044525]
  have w772088 : r ^ 2 - δ - D / T.card ≤ w530770 c u := by
    rw [w542239, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [v758105, hn]
  have := pow_le_pow_left₀ (w603083 u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

def w288673 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (w080701.w702044 p)), α ≠ γ → w369767 (fun ω α => Z α ω) →
    ∃ c, w718939 ξ κ Z (1 : Matrix A A (v608917 p)) α γ (w646265 α γ j) F c

theorem w362796 (hR : w970193 ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n)) (Z' : A' → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
    (w' : Matrix σ A' (v608917 p)) (a : σ × Fin n → ℝ≥0) (w512847 : w369767 (fun ω α => Z α ω)) (hZ' : w369767 (fun ω α => Z' α ω))
    (hw : w012146 w) (hw' : w012146 w') : w225675 (ξ Z w a) = w225675 (ξ Z' w' a) := by
  have e := (hR.gram Z w a a w512847 hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [w206583, w206583] at e
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 e

omit [NeZero p] in
theorem w192371 (lim : w521680) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : w560388.w623087 x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem w433175 (lim : w521680) (w592256 : w987148 ξ) (w739279 : w288673 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w) (t : w080701.w702044 p) (t' : v608917 p)
    (ht : t'.coeff 0 = t) :
    ξ Z (w470101 α γ t' w) (w646265 α γ j) =
      ξ Z (w470101 α γ (WittVector.teichmuller p t) w) (w646265 α γ j) := by
  obtain ⟨E, hE, w305471⟩ := w592256 (I := Bool) (τ := fun _ => σ) Z w
    (fun b => w470101 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => w646265 α γ j) w512847 hw
    (fun _ => w837729 hαγ _ w980481)
  obtain ⟨c, -, -, B, hB, fib⟩ := w739279 E α γ j {t} hαγ hE
  have w371273 : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have w118672 : ξ E (w470101 α γ t' 1) (w646265 α γ j) =
      ξ E (w470101 α γ (WittVector.teichmuller p t) 1) (w646265 α γ j) :=
    (fib t w371273 t' ht).1.symm.trans (fib t w371273 _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := w305471 (ε / 2) (half_pos hε)
  have h₁ := w192371 lim (half_pos hε).le (h true)
  have h₂ := w192371 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, w842319, w118672] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (w470101 α γ t' w) (w646265 α γ j))
    (ξ Z (w470101 α γ (WittVector.teichmuller p t) w) (w646265 α γ j))
    (w560388.w169362 hΦ (ξ E (w470101 α γ (WittVector.teichmuller p t) 1) (w646265 α γ j)))]

theorem w435568 (lim : w521680) (w592256 : w987148 ξ) (hR : w970193 ζ ξ κ) (w739279 : w288673 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w)
    (T : Finset (w080701.w702044 p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M, c.w106031 ∧
      c.v201174 ≤ v296260 n κ (fun i => w646265 α γ j (α, i)) - v296260 n κ (fun i => w646265 α γ j (γ, i)) ∧
      w225675 c = w225675 (ξ Z w (w646265 α γ j)) ∧ ∀ t ∈ T,
        dist (c.v892529 t) (ξ Z (w470101 α γ (WittVector.teichmuller p t) w) (w646265 α γ j)) ≤ ε ∧
        w225675 (ξ Z w (w646265 α γ j)) ^ 2 ≤ c.v748064 t (c.v892529 t) := by
  obtain ⟨E, hE, w305471⟩ := w592256 (I := T) (τ := fun _ => σ) Z w
    (fun t => w470101 α γ (WittVector.teichmuller p t.1) 1) (fun _ => w646265 α γ j) w512847 hw
    (fun _ => w837729 hαγ _ w980481)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := w739279 E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := w305471 ε hε
  have w060677 : ∀ t ∉ B, c.v892529 t = ξ E (w470101 α γ (WittVector.teichmuller p t) 1) (w646265 α γ j) ∧
      w225675 (ξ E 1 (w646265 α γ j)) ^ 2 ≤
        c.v748064 t (ξ E (w470101 α γ (WittVector.teichmuller p t) 1) (w646265 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have w888154 : w225675 (ξ E 1 (w646265 α γ j)) = w225675 (ξ Z w (w646265 α γ j)) :=
    w362796 hR E Z 1 w _ hE w512847 w980481 hw
  have Dg := w161759 Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, w225675 (w322504.w842033 Φ (hΦ Unit) x) = w225675 x := fun x => by
      have d := (w322504.w483992 Φ (hΦ Unit)).dist_eq x 0
      rw [w322504.w608777] at d
      exact d
    rw [← w904492.w628217.w528274 _ (t₀ : OnePoint (w080701.w702044 p)), w904492.w628217.w884748, iso, (w060677 t₀ ht₀).1]
    exact w362796 hR E Z _ w _ hE w512847 (w837729 hαγ _ w980481) hw
  · have d := w192371 lim hε.le (h ⟨t, ht⟩)
    rw [w904492.w628217.w884748, (w060677 t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [w842319] using d
  · rw [w904492.w628217.w884748, w904492.w628217.w199524, ← w888154]
    have f := w060677 t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem w508293 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem w973904 (lim : w521680) (w592256 : w987148 ξ) (hR : w970193 ζ ξ κ) (w739279 : w288673 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) {α γ : σ} (j : Fin n) (F : Finset (w080701.w702044 p)) (hαγ : α ≠ γ)
    (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w) : ∃ c, w718939 ξ κ Z w α γ (w646265 α γ j) F c := by
  have := w445453 (p := p)
  have : Denumerable (w080701.w702044 p) := (nonempty_denumerable _).some
  have := w560912.v452909 (L := w904492.w775528 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M)
  set q : ℕ ≃ w080701.w702044 p := (Denumerable.eqv (w080701.w702044 p)).symm
  set e := w646265 α γ j
  set D := v296260 n κ (fun i => e (α, i)) - v296260 n κ (fun i => e (γ, i))
  set r := w225675 (ξ Z w e)
  set z : w080701.w702044 p → W.M.F := fun t => ξ Z (w470101 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (w080701.w702044 p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := w603083 _
  have hz : ∀ t, w225675 (z t) = r := fun t => w362796 hR Z Z _ w e w512847 w512847 (w837729 hαγ _ hw) hw
  have w510844 : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm w305471 using fun k : ℕ =>
    w435568 lim w592256 hR w739279 Z w j hαγ w512847 hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).v748064 t (z t) := fun k t ht => by
    have l := w904492.w628217.w887848 (c k) (t : OnePoint (w080701.w702044 p)) ((c k).v892529 t) (z t)
    have d := mul_le_mul_of_nonneg_right (w305471 k t ht).1 (w603083 (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(w305471 k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have w257306 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • w080701.v090231 p ((T N).map
          ⟨((↑) : w080701.w702044 p → OnePoint (w080701.w702044 p)), OnePoint.coe_injective⟩) (w041104 z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := w999721 (T N) ⟨q 0, w510844 _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • w080701.v090231 p ((T N).map
          ⟨((↑) : w080701.w702044 p → OnePoint (w080701.w702044 p)), OnePoint.coe_injective⟩) (w041104 z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (w508293 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete w257306
  have Dg : c'.v593690 ≤ ENNReal.ofReal D := by
    refine (w904492.w628217.w396319 c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have w861866 : c'.w106031 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have w649051 := tendsto_iff_dist_tendsto_zero.1 lim'
  have w660422 : ∀ s : OnePoint (w080701.w702044 p), Tendsto (fun k => (c k).v892529 s) atTop (𝓝 (c'.v892529 s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => w904492.w628217.w348189 _ _ s) w649051)
  have w236658 : ∀ t : w080701.w702044 p, c'.v892529 t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((w660422 t).dist tendsto_const_nhds) (w508293 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (w305471 k t (w510844 t k hk)).1⟩))
  have w334765 : ∀ t : w080701.w702044 p, r ^ 2 ≤ c'.v748064 t (z t) := fun t => by
    have w831555 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (w508293 r)).sub (w649051.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at w831555
    refine le_of_tendsto w831555 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := w904492.w628217.w168996 (c k) c' (t : OnePoint (w080701.w702044 p)) (z t)
    rw [hz] at l
    linarith [con k t (w510844 t k hk)]
  refine ⟨c', w861866, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [w433175 lim w592256 w739279 Z w j hαγ w512847 hw t t' ht]
  exact ⟨w236658 t, w334765 t⟩

end Rule

end w933198
theorem w064563 : w933198 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ w592256 hR w739279 A σ _ _ _ _ Z w α γ j F hαγ w512847 hw
  exact w933198.w973904 lim w592256 hR w739279 Z w j F hαγ w512847 hw

end w439130.w906888.w565755.w569116
