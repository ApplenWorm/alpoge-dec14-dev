import P.M54040
import P.M85080

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w042033

theorem w120358 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ w109674 V a :=
  (le_ciSup (Set.finite_range fun l => w ((V *ᵥ a) l)).bddAbove l).trans
    (le_ciSup (Set.finite_range fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l)).bddAbove w)

theorem w218659 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V)
    (LinearMap.ker_eq_bot.2 hV)
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun f => f a) hg

theorem w532659 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (U : Matrix (Fin s) ι F)
    (hU : ∀ a, U *ᵥ (V *ᵥ a) = a) (a : Fin s → F) (R : ℝ) (ha : w109674 V a ≤ R)
    (w : InfinitePlace F) (k : Fin s) :
    w (a k) ≤ (∑ l, w (U k l)) * max R 0 := by
  have hk : a k = ∑ l, U k l * (V *ᵥ a) l := by
    conv_lhs => rw [← hU a]
    rfl
  rw [hk, Finset.sum_mul]
  refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (((w120358 V a w l).trans ha).trans (le_max_left _ _))
    (AbsoluteValue.nonneg _ _)

end w042033

open w042033 in
theorem w716192 : w042033 := by
  intro hden F ι _ _ _ _ s V Φ S hst R
  obtain ⟨N, hN, hint⟩ := hden F ι s V Φ S hst
  obtain ⟨U, hU⟩ := w218659 V hst.1
  set B : ℝ := N * ∑ k, ∑ φ : F →+* ℂ, (∑ l, InfinitePlace.mk φ (U k l)) * max R 0
  have hfin : (Set.univ.pi fun _ : Fin s =>
      {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Embeddings.finite_of_norm_le F ℂ B
  have w595136 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun a : Fin s → F => fun k => (N : F) * a k := fun a b h =>
    funext fun k => mul_left_cancel₀ w595136 (congrFun h k)
  refine (hfin.preimage hinj.injOn).subset fun a ⟨hai, w350021⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro k
  refine ⟨hint a hai k, fun φ => ?_⟩
  have hnn : ∀ k' (φ' : F →+* ℂ), 0 ≤ (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
      (le_max_right _ _)
  have h1 : ‖φ (a k)‖ ≤ (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 := by
    rw [← InfinitePlace.apply]
    exact w532659 V U hU a R w350021 _ k
  have h2 : (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 ≤
      ∑ k', ∑ φ' : F →+* ℂ, (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    (Finset.single_le_sum (f := fun φ' : F →+* ℂ => (∑ l, InfinitePlace.mk φ' (U k l)) * max R 0)
      (fun φ' _ => hnn k φ') (Finset.mem_univ φ)).trans
      (Finset.single_le_sum (f := fun k' => ∑ φ' : F →+* ℂ,
        (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0)
        (fun k' _ => Finset.sum_nonneg fun φ' _ => hnn k' φ') (Finset.mem_univ k))
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open w439130.v447140.v804606 (w006383 w311873 w809931)

namespace w430172
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem w794822 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem w242768 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact w794822 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem w165572 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ w213331 V Φ, z ∉ W := by
  obtain ⟨c, hc, w005232⟩ := w242768 V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact w005232 w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem w608551 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ w213331 V Φ ∧ w109674 V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ w213331 V Φ, y ∉ W ∧
      ∀ z ∈ w213331 V Φ, z ∉ W → w109674 V y ≤ w109674 V z := by
  obtain ⟨z₀, hz₀, w725627⟩ := w165572 V Φ S hΦ hW
  have hf : {z | (z ∈ w213331 V Φ ∧ z ∉ W) ∧ w109674 V z ≤ w109674 V z₀}.Finite :=
    (hfin (w109674 V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, w072924⟩, w496919⟩, w159613⟩ :=
    Set.exists_min_image _ (w109674 V) hf ⟨z₀, ⟨hz₀, w725627⟩, le_rfl⟩
  refine ⟨y, hy, w072924, fun z hz w925840 => ?_⟩
  by_cases h : w109674 V z ≤ w109674 V z₀
  · exact w159613 z ⟨⟨hz, w925840⟩, h⟩
  · exact w496919.trans (not_le.mp h).le

end w430172

open w430172 in
theorem w108452 : w430172 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ w213331 V Φ, y ∉ U ∧
      ∀ z ∈ w213331 V Φ, z ∉ U → w109674 V y ≤ w109674 V z :=
    fun U hU => w608551 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU w747750 using hex
  set x : Fin s → Fin s → F := fun i => g (w006383 g i.val)
  have hrank := w311873 g hgU
  have w431676 := w809931 g
  have w713276 : ∀ k < s, w006383 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : w006383 g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← w431676 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := w713276 k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => w747750 _ hk z hz ?_⟩
    rw [← w431676 k.val k.isLt.le]
    exact hzf

end w439130.w078010

end

noncomputable section
namespace w439130.w078010

theorem w223948 : w816170 := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨w557112, w159613⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero w557112
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (w159613 k).2 _ (w159613 k').1 (hind.notMem_span_image hout)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open w439130.w906888 (w697787 w053831)
open w351061 (ht)

namespace w808638

variable {F : Type} [Field F] [NumberField F]

theorem w038942 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem w429164 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem w541291 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem w763970 (x : 𝓞 F) : house (x : F) ≤ Real.exp (w439130.v896959.w168457 x) := by
  rw [w439130.v896959.w168457, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end w808638

theorem w492981 : w808638 := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ w213331 V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine w808638.w429164 w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (w808638.w038942 w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, w109674 V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * w697787 F) := by
    intro i
    rw [w109674, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine (w808638.w541291 w _).trans
      ((w808638.w763970 _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra w713276
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => w713276 ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open w439130.One (lead)

namespace w751225
variable {F ι : Type} [Field F] {s : ℕ}

theorem w238415 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * w849024 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [w849024, Matrix.mul_apply]

theorem v230108 (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem w312212 [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have w713276 : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact w713276 (hV (funext fun i => (hι ⟨i⟩).elim))

theorem w470561 (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end w751225

open w751225 in
theorem w208643 : w751225 := by
  intro w807590 w247499 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨w960863, w728376, w240261⟩ := w807590 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := w312212 V hSt.1
  have key := w247499 F ι j (w849024 V C j) Φ S w960863 w728376 T o o' ?_ ?_
  · rw [← w470561 j (fun k => Real.log (w109674 V (fun i => C i k)))]
    simpa only [w240261] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := v230108 τ₀ j τ
    have h := ho w hw τ'
    rw [w238415, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := v230108 τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, w849024, Matrix.submatrix_submatrix] using h

end w439130.w078010

end

namespace w439130.w078010
open Module Matrix

namespace w171155

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem w190182 (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end w171155

open w171155 in
theorem w092091 : w171155 := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' L M.row
  rw [w190182 M h] at w477261
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli w477261.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end w439130.w078010

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w614174

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem w120358 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ w109674 V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem w143034 (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < w109674 V a := by
  have w814983 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp w814983
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (w120358 V a w l)

end w614174

theorem w357198 : w614174 := fun _ _ _ _ _ _ _ V a =>
  ⟨w614174.w120358 V a, w614174.w143034 V a⟩

end w439130.w078010

end
