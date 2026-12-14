import P.M23981
import P.M55077
import P.M66031
import P.M41242
section

noncomputable section

namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix w839857

theorem w218146 {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : w750765 C₃) : w191038 (w004418
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T w254510 w461042 hF a b x lam w159613 k hk w578897 w328243
  by_contra w713276
  set ω := v633096 (w209229 x k hk.le) with w151379
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with w836095
  set I₀ := w693338 n k hk.le with hI₀
  have w579870 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨w605702, hmono⟩ := w164605.2.2.2.2.2.2.2 K n R L T w254510 w461042 hF a b x lam w159613
  have w840653 : 0 ≤ Real.log |(discr K : ℝ)| := (w164605.2.2.2.2.2.2.1 K n R L T).1
  have w314189 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (w159613.2 j).1.1 i
  have w321595 : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have w691372 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have w830054 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp w159613.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have w581316 : w976337 k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← w818077 hk.le, ← (w223864 K n k X X).2.2, w151379]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have w038838 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (w452042 w830054 (w581316.trans h)) I₀
    simp at h2
  have w180174 : ω ∈ w190604 L ω := w147124.mpr fun J w513829 => w513829
  obtain ⟨ω₁, w296517, hω₁⟩ : ∃ ω₁ ∈ w190604 L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact w713276 (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr w180174)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp w038838
  let φ : ({g : Fin k → Fin R // w297561 L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => w297561 L g.1) (fun _ => Pi.single c₀ 1)
  have w477261 : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have w367927 : ω₂ ∈ w190604 L ω := Submodule.sub_mem _ w296517 (Submodule.smul_mem _ _ w180174)
    have w673175 : ω c₀ ≠ 0 := hc₀
    have w564262 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ w673175, sub_self]
    have w861681 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have w118788 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact w147124.mp w367927 g hg
        · simp [φ, single_dotProduct, w564262]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply w861681
    funext l
    have := w118788 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have w957359 : ∀ (g : Fin k → Fin R) l, w297561 L g l ∈ S := fun g l =>
    w406140 S _ fun a b => (w691372 _).mpr (w321595 _ _)
  have w511682 : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact w957359 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have w883410 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (w297561 L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := w085047 (w312628 w.1) (Matrix.of fun a b => L (g b) (w988794 n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (w839857.w541291 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact w883410 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, w746062, hyS, hyv⟩ := w543612 (Nat.choose_pos hk.le) φ w477261
  have w716559 : ∀ g : Fin k → Fin R, w297561 L g ⬝ᵥ ω = 0 → w297561 L g ⬝ᵥ y = 0 :=
    fun g hg => w746062 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using w746062 (Sum.inr ())
  have w110784 : ∀ l, IsIntegral ℤ (y l) := fun l => (w691372 _).mp (hyS S w511682 l)
  set w488775 : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with w259668
  have w063668 : 0 ≤ w488775 := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ w488775 := fun w l =>
    hyv w.1 _ (w312628 w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := w976337 k (adjugate X) *ᵥ y with w930953
  obtain ⟨I, w521321, w476261⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have w849748 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have w178158 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : w976337 k X *ᵥ δ = X.det ^ k • y := by
        have w491196 := w703915 k X
        calc w976337 k X *ᵥ δ = (w976337 k X * w976337 k (adjugate X)) *ᵥ y := by
              rw [w930953, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [w491196, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = w976337 k X *ᵥ δ := h1.symm
        _ = w976337 k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ w849748
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, w581316]
    have h2 := congrFun w178158 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at w178158
    exact hy0 ((smul_eq_zero.mp w178158).resolve_left (pow_ne_zero _ w830054))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine w406140 S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (w691372 _).mpr (w314189 c r)
  have w841084 : IsIntegral ℤ (δ I) := by
    rw [← w691372, w930953]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (w406140 S _ fun a b => hadj _ _) (hyS S w511682 J)
  have w770318 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (w691372 _).mp (w406140 S _ fun a b => (w691372 _).mpr (w314189 _ _))
  have w068060 : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (w254510 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (w254510 w i) j)).mp (hF.1 w))).ne_zero
  have w821403 : ∀ v ∈ T, (Matrix.of fun i j => L (w461042 v i) j).det ≠ 0 := fun v w573381 =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (w461042 v i) j)).mp (hF.2 v w573381))).ne_zero
  have w003307 : ∀ v : FinitePlace K, 0 < w131120 v := fun v => by
    unfold w131120
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have w089497 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (w254510 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (w254510 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(w159613.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((w911996.w539137 L T w254510 w461042).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((w911996.w539137 L T w254510 w461042).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (w254510 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have w405861 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (w461042 v i) j) *ᵥ x j) i) ≤ w131120 v ^ (-(a v i : ℤ)) * 1 := by
    intro v w573381 i j
    rw [mul_one]
    exact (w159613.2 j).1.2 v w573381 i
  have hinf := fun w : InfinitePlace K => w059925 (w312628 w.1)
    (fun m => Nat.cast_nonneg m) L (w254510 w) (w068060 w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) w605702 (w089497 w) (Real.exp_pos h₁).le
    (fun r l => (w839857.w541291 w _).trans (hL r l).2) hk.le w038838 y w716559 I
  choose w003597 w817906 w607588 using hinf
  have hfin := fun (v : FinitePlace K) (w573381 : v ∈ T) => w059925
    (w264088 v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (w461042 v) (w821403 v w573381) x
    (fun i => w131120 v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (w003307 v) _)
    (fun _ => one_pos) (w405861 v w573381) zero_le_one (fun r l => w038942 v (w321595 r l))
    hk.le w038838 y w716559 I
  choose! w990159 w134339 w353089 using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => w605702 j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (w988794 n k I b))⁻¹ with hρ
  have w401770 : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (w605702 _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (w605702 _).le))
  have w128625 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set w351293 : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with w524708
  have w814089 : 0 < w351293 := by rw [w524708]; positivity
  have w128966 : 0 < w488775 := by rw [w259668]; positivity
  have w662433 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (w254510 w i) j).det ^ k * w (δ I) *
        w (w297561 L (fun a => w254510 w (w988794 n k (w003597 w) a)) ⬝ᵥ ω) ≤
      w351293 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * w488775 * ρ := fun w =>
    (w607588 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) w063668) (mul_nonneg w814089.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) w401770)
  have w715335 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (w461042 v i) j).det ^ k * v (δ I) *
        v (w297561 L (fun a => w461042 v (w988794 n k (w990159 v) a)) ⬝ᵥ ω) ≤
      (∏ i, w131120 v ^ (-(a v i : ℤ))) ^ k := by
    intro v w573381
    have w722820 : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => w038942 v (w110784 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, w131120 v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (w003307 v) _).le) _
    refine (w353089 v w573381).trans ?_
    calc _ = (∏ i, w131120 v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, w131120 v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left w722820 hP0
      _ = _ := mul_one _
  have w137697 := w706864 (k := k) T
    (fun w => w (Matrix.of fun i j => L (w254510 w i) j).det) (fun w => w (δ I))
    (fun w => w (w297561 L (fun a => w254510 w (w988794 n k (w003597 w) a)) ⬝ᵥ ω))
    (fun w => w351293 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * w488775 * ρ)
    (fun v => v (Matrix.of fun i j => L (w461042 v i) j).det) (fun v => v (δ I))
    (fun v => v (w297561 L (fun a => w461042 v (w988794 n k (w990159 v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, w131120 v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    w662433 w715335
  have hU : (∏ w : InfinitePlace K,
        (w351293 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * w488775 * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, w131120 v ^ (-(a v i : ℤ))) ^ k =
      w351293 ^ d * w488775 ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (w289223 (w911996.w539137 L T w254510 w461042) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (w351293 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * w488775 * ρ) ^ w.mult =
        (w351293 * w488775 * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (w351293 * w488775 * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, w100098]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T w254510 w461042 hF a b x lam w159613
  have w417679 : (∏ j, lam j) ^ d * Real.exp (w289223 (w911996.w539137 L T w254510 w461042) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * w111614 K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := w972147 w476261 w841084 (house_nonneg (δ I))
      (fun w => w839857.w541291 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set w688233 : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with w742565
  have w731203 : 1 ≤ w688233 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have w109648 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => w254510 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => w461042 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => w254510 w = γ),
          w (Matrix.of fun i j => L (w254510 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => w461042 v = γ), v (Matrix.of fun i j => L (w461042 v i) j).det) *
        w688233 ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have w034449 : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => w254510 w = γ),
          w (Matrix.of fun i j => L (w254510 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => w461042 v = γ), v (Matrix.of fun i j => L (w461042 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases w713276 : (Finset.univ.filter fun w => w254510 w = γ).Nonempty ∨
        (T.filter fun v => w461042 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases w713276 with ⟨w, hw⟩ | ⟨v, w573381⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact w068060 w
        · rw [Finset.mem_filter] at w573381
          rw [← w573381.2]
          exact w821403 v w573381.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (w691372 _).mp (w406140 S _ fun i j => (w691372 _).mpr (w321595 _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ w688233 := fun w =>
        (w085047 (w312628 w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (w839857.w541291 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [w742565]))
      have h1 := w972147 hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => w254510 w = γ) (T.filter fun v => w461042 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => w254510 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => w254510 w = γ),
            w (Matrix.of fun i j => L (w254510 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => w461042 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => w461042 v = γ), v (Matrix.of fun i j => L (w461042 v i) j).det :=
        Finset.prod_congr rfl fun v w573381 => by rw [(Finset.mem_filter.mp w573381).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((w648759 w731203 _).trans_eq (by rw [hd])) w034449)
    · rw [not_or] at w713276
      rw [Finset.not_nonempty_iff_eq_empty.mp w713276.1, Finset.not_nonempty_iff_eq_empty.mp w713276.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ w731203
  have w213908 := w139526 w254510 T w461042 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (w254510 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (w461042 v i) j).det) w109648 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at w213908
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have w552714 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨w499321, w131401⟩ := w164605.2.2.1 K _ ω w038838
  have w994962 : (d : ℝ) ≠ 0 := w579870.ne'
  have w717374 : Real.log (w126728 ω) = (d : ℝ) * v818239 ω := by
    rw [v818239, hd]
    field_simp
  have w064738 : 1 ≤ w126728 ω := by
    have h0 : 0 ≤ Real.log (w126728 ω) := by rw [w717374]; exact mul_nonneg w579870.le w131401
    exact (Real.log_nonneg_iff w499321).mp h0
  have w461422 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => w254510 w (w988794 n k (w003597 w) a)) = γ),
          w467041 w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => w461042 v (w988794 n k (w990159 v) a)) = γ), w369295 v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => w254510 w (w988794 n k (w003597 w) a)) = γ),
          w (w297561 L (fun a => w254510 w (w988794 n k (w003597 w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => w461042 v (w988794 n k (w990159 v) a)) = γ),
          v (w297561 L (fun a => w461042 v (w988794 n k (w990159 v) a)) ⬝ᵥ ω)) * (c₂ ^ d * w126728 ω) := by
    intro γ
    by_cases w713276 : (Finset.univ.filter fun w => (fun a => w254510 w (w988794 n k (w003597 w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => w461042 v (w988794 n k (w990159 v) a)) = γ).Nonempty
    · have w187941 : w297561 L γ ⬝ᵥ ω ≠ 0 := by
        rcases w713276 with ⟨w, hw⟩ | ⟨v, w573381⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact w817906 w
        · rw [Finset.mem_filter] at w573381
          rw [← w573381.2]
          exact w134339 v w573381.1
      have w927372 : ∀ w : InfinitePlace K, w (w297561 L γ ⬝ᵥ ω) ≤ c₂ * w467041 w ω := by
        intro w
        have h := w312628 w.1 (Fin (n.choose k)) (fun l => w297561 L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * w467041 w ω)
          (mul_nonneg (by positivity) (w839857.w126694 w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (w883410 w γ l) (w302848 w ω l) (apply_nonneg _ _) (by positivity))
        calc w (w297561 L γ ⬝ᵥ ω) = w.1 (∑ l, w297561 L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * w467041 w ω := by rw [Fintype.card_fin, hc₂]; ring
      have w951145 : ∀ v : FinitePlace K, v (w297561 L γ ⬝ᵥ ω) ≤ w369295 v ω := by
        intro v
        have h := w264088 v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => w297561 L γ l * ω l) (w369295 v ω) (w839857.w980710 v ω) (fun l => by
            rw [map_mul]
            calc v.1 (w297561 L γ l) * v.1 (ω l) ≤ 1 * w369295 v ω :=
                  mul_le_mul (w038942 v ((w691372 _).mp (w957359 γ l))) (w634876 v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = w369295 v ω := one_mul _)
        calc v (w297561 L γ ⬝ᵥ ω) = v.1 (∑ l, w297561 L γ l * ω l) := rfl
          _ ≤ 1 * w369295 v ω := h
          _ = w369295 v ω := one_mul _
      have h1 := w326643 w038838 w187941 (by linarith) w927372 w951145
        (Finset.univ.filter fun w => (fun a => w254510 w (w988794 n k (w003597 w) a)) = γ)
        (T.filter fun v => (fun a => w461042 v (w988794 n k (w990159 v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => w254510 w (w988794 n k (w003597 w) a)) = γ),
            w (w297561 L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => w254510 w (w988794 n k (w003597 w) a)) = γ),
            w (w297561 L (fun a => w254510 w (w988794 n k (w003597 w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => w461042 v (w988794 n k (w990159 v) a)) = γ),
            v (w297561 L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => w461042 v (w988794 n k (w990159 v) a)) = γ),
            v (w297561 L (fun a => w461042 v (w988794 n k (w990159 v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v w573381 => by rw [(Finset.mem_filter.mp w573381).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((w648759 w552714 _).trans_eq (by rw [hd])) w499321.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at w713276
      rw [Finset.not_nonempty_iff_eq_empty.mp w713276.1, Finset.not_nonempty_iff_eq_empty.mp w713276.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w552714) w064738
  have w663907 := w139526 (fun w => fun a => w254510 w (w988794 n k (w003597 w) a)) T
    (fun v => fun a => w461042 v (w988794 n k (w990159 v) a)) (fun w => w467041 w ω)
    (fun w => w (w297561 L (fun a => w254510 w (w988794 n k (w003597 w) a)) ⬝ᵥ ω)) (fun v => w369295 v ω)
    (fun v => v (w297561 L (fun a => w461042 v (w988794 n k (w990159 v) a)) ⬝ᵥ ω)) w461422
    (fun w => w839857.w126694 w ω) (fun v => w839857.w980710 v ω)
  have w360830 := w679283 w038838 w770318 T
  have w445991 : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (w605702 _) (w605702 _)
  have w718949 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have w903072 : 0 < ∏ b, lam (w988794 n k I b) := Finset.prod_pos fun b _ => w605702 _
    have hl := w605702 ⟨k - 1, by omega⟩
    have h := w566590 w605702 hmono hk w578897 w521321
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (w988794 n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos w903072 hl)).mpr h
  have w423507 : 0 ≤ (∏ w : InfinitePlace K,
        w (w297561 L (fun a => w254510 w (w988794 n k (w003597 w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (w297561 L (fun a => w461042 v (w988794 n k (w990159 v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (w254510 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (w461042 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have w123343 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (w289223 (w911996.w539137 L T w254510 w461042) a b) := by positivity
  have w463900 := w098638 w499321 w445991 w814089 w128966 w401770 w123343 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < w688233) w423507 hD0 w360830 w663907 hΔ w213908
    (w137697.trans_eq hU) w417679 w718949
  rw [Real.log_exp] at w463900
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at w463900
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (w254510 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := w169243 hk.le hR1 hh₁
  rw [← w524708, ← w259668, ← hc₂, ← w742565] at hconst
  have hs : 1 + h₁ ≤ w111614 K h₁ := by unfold w111614; linarith
  have w307765 : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have w047994 := mul_le_mul_of_nonneg_left hconst w579870.le
  have w260135 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs w307765) w579870.le
  have w937202 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have w645496 := mul_le_mul_of_nonneg_right w937202 (mul_nonneg w579870.le w131401)
  have w224179 : 0 ≤ (C₃ n R d : ℝ) * w111614 K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold w111614; linarith)
  have w110546 : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have w453312 : (k : ℝ) ≤ d * n := by
    have w999132 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := w999132
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right w110546 (Nat.cast_nonneg n)
  have w239012 := mul_le_mul_of_nonneg_right w453312 w224179
  have w427851 := w328243
  push_cast [w004418] at w427851
  have w210908 := mul_lt_mul_of_pos_left w427851 w579870
  have w881752 := mul_nonneg w579870.le w131401
  rw [w717374] at w463900
  linarith [w463900, w047994, w260135, w645496, w239012, w210908, w881752]

end w403962.w560503
