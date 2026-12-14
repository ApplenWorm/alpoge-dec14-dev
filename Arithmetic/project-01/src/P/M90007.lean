import Mathlib
import P.M05246
import P.M99736

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Matrix

namespace X

variable {L : Type} [Field L]

lemma w595146 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) :
    v M.det ≤ w220534 v (Fintype.card ι).factorial * ∏ i, v885041 v M i :=
  w083482 v M _ (Finset.prod_nonneg fun i _ => w625462 v M i)
    (fun σ => Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => w854173 v M i (σ i)))

lemma w792583 (v : AbsoluteValue L ℝ) (n : ℕ) : 0 < w220534 v n.factorial :=
  lt_of_lt_of_le one_pos (w230006 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)))

lemma w118383 (v : AbsoluteValue L ℝ) (n : ℕ) :
    w220534 v n.factorial ≤ n.factorial := by
  by_cases w573381 : IsNonarchimedean ⇑v
  · rw [w704836 w573381]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [w298924 w573381]

lemma w722433 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log (w220534 v (Fintype.card ι).factorial) ≤ v282432 v M := by
  have hP : 0 < ∏ i, v885041 v M i := Finset.prod_pos fun i _ => w525061 v M hM i
  have hc := w792583 v (Fintype.card ι)
  have h := Real.log_le_log (v.pos hM) (w595146 v M)
  rw [Real.log_mul hc.ne' hP.ne',
    Real.log_prod (fun i _ => (w525061 v M hM i).ne')] at h
  unfold v282432
  linarith

lemma w420341 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log ((Fintype.card ι).factorial : ℝ) ≤ v282432 v M :=
  le_trans (neg_le_neg (Real.log_le_log (w792583 v _) (w118383 v _)))
    (w722433 v M hM)

lemma w105469 {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue L ℝ} (w573381 : IsNonarchimedean ⇑v) (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    0 ≤ v282432 v M := by
  have h := w722433 v M hM
  rwa [w704836 w573381, Real.log_one, neg_zero] at h

lemma w264918 {E α : Type} [AddCommGroup E] [Module L E] [Module.Finite L E]
    (W : Submodule L E) (F : α → E) (hF : Submodule.span L (Set.range F) = W) (n : ℕ)
    (hn : Module.finrank L W = n) :
    ∃ c : Fin n → α, LinearIndependent L (F ∘ c) ∧ Submodule.span L (Set.range (F ∘ c)) = W := by
  obtain ⟨κ', a, _, w217862, hli⟩ := exists_linearIndependent' L F
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = n := by
    rw [← finrank_span_eq_card hli, w217862, hF, hn]
  let e : Fin n ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hF, ← w217862]
  congr 1
  exact e.surjective.range_comp (F ∘ a)

theorem w492217 {r r' : ℕ} (v : AbsoluteValue L ℝ) (M M' : Matrix (Fin r) (Fin r) L)
    (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (hT : ∀ d, T.mulVec d = 0 → d = 0)
    (w247499 : M * S = diagonal la * (M * T)) (w626475 : M' * S = diagonal la' * (M' * T))
    (ha : 0 < a) (hla : ∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i))
    (w771293 : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤ v282432 v M + v282432 v M' + 2 * Real.log (w488808 v r) := by
  classical
  have hcf := w792583 v r
  have w553998 : w220534 v r.factorial ≤ w488808 v r := by
    rw [w059686]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · exact le_mul_of_one_le_right hcf.le (one_le_pow₀ (w230006 v hpos))
  rcases Nat.eq_zero_or_pos r' with h0 | hk
  · subst h0
    have h1 := hla ∅ (by simp)
    have h2 := w771293 ∅ (by simp)
    rw [Finset.prod_empty] at h1 h2
    have w239942 := Real.log_le_log ha h1
    rw [Real.log_one] at w239942
    have w667311 := Real.log_nonneg h2
    have hD := w722433 v M hM
    have hD' := w722433 v M' hM'
    have hk := Real.log_le_log hcf w553998
    rw [Fintype.card_fin] at hD hD'
    linarith
  · have hcol : ∀ (N : Matrix (Fin r) (Fin r') L) (d : Fin r' → L),
        (∑ b, d b • fun l => N l b) = N.mulVec d := by
      intro N d
      funext l
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have w634191 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => T l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have h := hT d (by rw [← hcol]; exact hd)
        exact fun i => congrFun h i
    have w227885 : r' ≤ r := by simpa using w634191.fintype_card_le_finrank
    have w300052 : ∀ i, la i ≠ 0 := by
      intro i hi
      obtain ⟨J, w513829, w380577⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := r' - 1) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega)
      have w028466 : i ∉ J := fun h => by simpa using w513829 h
      have hc : (insert i J).card = r' := by
        rw [Finset.card_insert_of_notMem w028466, w380577]
        omega
      have h := hla _ hc
      rw [Finset.prod_insert w028466, hi, map_zero, zero_mul] at h
      linarith
    have w064977 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => S l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have hSd : S.mulVec d = 0 := by rw [← hcol]; exact hd
        have h1 : (diagonal la * (M * T)).mulVec d = 0 := by
          rw [← w247499, ← Matrix.mulVec_mulVec, hSd, Matrix.mulVec_zero]
        have h2 : (M * T).mulVec d = 0 := by
          funext i
          have h3 := congrFun h1 i
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at h3
          exact (mul_eq_zero.mp h3).resolve_left (w300052 i)
        rw [← Matrix.mulVec_mulVec] at h2
        have h4 := hT d (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
        exact fun i => congrFun h4 i
    have h := w018216.w468464 v M M' S T hM hM' w064977 w634191 la la'
      (by rw [Matrix.mul_assoc]; exact w247499) (by rw [Matrix.mul_assoc]; exact w626475) a a' ha
      (by rw [Fintype.card_fin]; exact hk) (by rw [Fintype.card_fin]; exact hla)
      (by rw [Fintype.card_fin]; exact w771293)
    rwa [Fintype.card_fin] at h

end X

open NumberField in
theorem w441309 {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (∀ S : Finset (FinitePlace L),
      ∑ w ∈ S, X.v282432 w.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) ∧
    (∀ v : InfinitePlace L,
      X.v282432 v.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) := by
  classical
  set w384715 : ℝ := Real.log ((Fintype.card ι).factorial : ℝ) with w546090
  have w524954 : 0 ≤ w384715 := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have w908846 : ∀ i, M i ≠ 0 := fun i h =>
    hM (Matrix.det_eq_zero_of_row_eq_zero i (fun l => by simp [h]))
  let E : Set (FinitePlace L) :=
    (⋃ p ∈ ({p : ι × ι | M p.1 p.2 ≠ 0} : Set (ι × ι)),
      Function.mulSupport (fun w : FinitePlace L => w.1 (M p.1 p.2))) ∪
    Function.mulSupport (fun w : FinitePlace L => w.1 M.det)
  have hE : E.Finite := by
    refine Set.Finite.union ?_ (FinitePlace.hasFiniteMulSupport hM)
    exact Set.Finite.biUnion (Set.toFinite _) (fun p hp => FinitePlace.hasFiniteMulSupport hp)
  have w164252 : ∀ w ∉ E, ∀ i, X.v885041 w.1 M i = 1 := by
    intro w hw i
    obtain ⟨w702372, w308160⟩ : ∃ l, M i l ≠ 0 := Function.ne_iff.mp (w908846 i)
    have : Nonempty ι := ⟨w702372⟩
    have w313712 : ∀ l, M i l ≠ 0 → w.1 (M i l) = 1 := by
      intro l hl
      by_contra h
      exact hw (Or.inl (Set.mem_biUnion (x := (i, l)) hl h))
    apply le_antisymm
    · apply ciSup_le
      intro l
      by_cases hl : M i l = 0
      · simp [hl]
      · exact (w313712 l hl).le
    · exact (w313712 w702372 w308160).symm.le.trans (X.w854173 w.1 M i w702372)
  have hh : ∀ T : Finset (FinitePlace L), E ⊆ ↑T → ∀ i, Height.logHeight (M i) =
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.v885041 v.1 M i) +
        ∑ w ∈ T, Real.log (X.v885041 w.1 M i) := by
    intro T hT i
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (w908846 i)]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply]
    have hsub : Function.mulSupport (fun w : FinitePlace L => ⨆ l, w.val (M i l)) ⊆ ↑T := by
      intro w hw
      by_contra w738511
      exact hw (w164252 w (fun h => w738511 (hT h)) i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hpi : ∀ v : InfinitePlace L, 0 < ⨆ l, v.val (M i l) :=
      fun v => X.w525061 v.1 M hM i
    have hpf : ∀ w : FinitePlace L, 0 < ⨆ l, w.val (M i l) :=
      fun w => X.w525061 w.1 M hM i
    have hA : (∏ v : InfinitePlace L, (⨆ l, v.val (M i l)) ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne'
    have hB : (∏ w ∈ T, ⨆ l, w.val (M i l)) ≠ 0 := (Finset.prod_pos fun w _ => hpf w).ne'
    rw [Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'),
      Real.log_prod (fun w _ => (hpf w).ne')]
    simp only [Real.log_pow]
    rfl
  have hpf : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (v.1 M.det) +
        ∑ w ∈ T, Real.log (w.1 M.det) = 0 := by
    intro T hT
    have h := NumberField.prod_abs_eq_one hM
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at h
    have hsub : Function.mulSupport (fun w : FinitePlace L => w.val M.det) ⊆ ↑T :=
      fun w hw => hT (Or.inr hw)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
    have hA : (∏ v : InfinitePlace L, v.val M.det ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (v.1.pos hM) _).ne'
    have hB : (∏ w ∈ T, w.val M.det) ≠ 0 := (Finset.prod_pos fun w _ => w.1.pos hM).ne'
    have h2 := congrArg Real.log h
    rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (v.1.pos hM) _).ne'),
      Real.log_prod (fun w _ => (w.1.pos hM).ne')] at h2
    simp only [Real.log_pow] at h2
    exact h2
  have key : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ i, Height.logHeight (M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.v282432 v.1 M + ∑ w ∈ T, X.v282432 w.1 M := by
    intro T hT
    have h0 := hpf T hT
    have e1 : ∑ i, ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.v885041 v.1 M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.v885041 v.1 M i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have e2 : ∑ i, ∑ w ∈ T, Real.log (X.v885041 w.1 M i) = ∑ w ∈ T, ∑ i, Real.log (X.v885041 w.1 M i) :=
      Finset.sum_comm
    calc ∑ i, Height.logHeight (M i)
        = ∑ i, (∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.v885041 v.1 M i) +
            ∑ w ∈ T, Real.log (X.v885041 w.1 M i)) := Finset.sum_congr rfl fun i _ => hh T hT i
      _ = ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.v885041 v.1 M i) +
            ∑ w ∈ T, ∑ i, Real.log (X.v885041 w.1 M i) := by rw [Finset.sum_add_distrib, e1, e2]
      _ = _ := by
          simp only [X.v282432, mul_sub, Finset.sum_sub_distrib]
          linarith
  have w930220 : ∀ w : FinitePlace L, 0 ≤ X.v282432 w.1 M := fun w =>
    X.w105469 (fun x y => FinitePlace.add_le w x y) M hM
  have w494033 : ∀ v : InfinitePlace L, -w384715 ≤ X.v282432 v.1 M := fun v =>
    X.w420341 v.1 M hM
  have w017395 : ∑ v : InfinitePlace L, (v.mult : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w800715 : -(Module.finrank ℚ L * w384715) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * X.v282432 v.1 M := by
    have h : ∑ v : InfinitePlace L, (v.mult : ℝ) * (-w384715) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.v282432 v.1 M :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w494033 v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, w017395] at h
    linarith
  refine ⟨fun S => ?_, fun v0 => ?_⟩
  · have hT : E ⊆ ↑(S ∪ hE.toFinset) := by
      intro w hw
      simp [hw]
    have hk := key _ hT
    have hST : ∑ w ∈ S, X.v282432 w.1 M ≤ ∑ w ∈ S ∪ hE.toFinset, X.v282432 w.1 M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => w930220 w)
    linarith
  · have hk := key hE.toFinset (by intro w hw; simpa using hw)
    have w404670 : 0 ≤ ∑ w ∈ hE.toFinset, X.v282432 w.1 M := Finset.sum_nonneg fun w _ => w930220 w
    have w961853 : (v0.mult : ℝ) * (X.v282432 v0.1 M + w384715) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.v282432 v.1 M + w384715) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * (X.v282432 v.1 M + w384715))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [w494033 v])) (Finset.mem_univ v0)
    have w354342 : ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.v282432 v.1 M + w384715) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.v282432 v.1 M + Module.finrank ℚ L * w384715 := by
      rw [← w017395, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hm1 : (1 : ℝ) ≤ v0.mult := InfinitePlace.one_le_mult
    have hnn : 0 ≤ X.v282432 v0.1 M + w384715 := by linarith [w494033 v0]
    have h3 : X.v282432 v0.1 M + w384715 ≤ (v0.mult : ℝ) * (X.v282432 v0.1 M + w384715) :=
      le_mul_of_one_le_left hnn hm1
    linarith

theorem w803503 {L w300491 ι : Type} [Field L] [Fintype ι] (V V' : Submodule L (w300491 → L))
    (g : ι → w300491 → L) (Z Z' : Finset w300491) (w528567 : V' ≤ V)
    (hg : Submodule.span L (Set.range g) = V)
    (w518767 : ∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) :
    ∃ (z z' : Fin (v857391 V Z) ↪ w300491) (c : Fin (v857391 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
      (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧
      (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
      ∀ (v : AbsoluteValue L ℝ) (s t : w300491 → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
        (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
        (∀ I : Finset (Fin (v857391 V Z)), I.card = v857391 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
        (∀ I : Finset (Fin (v857391 V Z)), I.card = v857391 V' Z →
          ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
          Real.log a - Real.log a' ≤ X.v282432 v (Matrix.of fun i l => g (c l) (z i)) +
            X.v282432 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * Real.log (X.w488808 v (v857391 V Z)) := by
  classical
  set w118882 : (w300491 → L) →ₗ[L] (Z → L) := LinearMap.funLeft L L (Subtype.val : Z → w300491) with w085801
  have w628229 : ∀ (φ : w300491 → L) (x : Z), w118882 φ x = φ x.1 := fun φ x => rfl
  have hgV : ∀ a, g a ∈ V := fun a => by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
  have w000881 : ∀ (d : Fin (v857391 V Z) → L) (c : Fin (v857391 V Z) → ι) (p : w300491),
      (∑ l, d l • g (c l)) p = ∑ l, g (c l) p * d l := by
    intro d c p
    simp [Finset.sum_apply, mul_comm]
  obtain ⟨c, w523707, w328884⟩ := X.w264918 (V.map w118882) (fun a => w118882 (g a)) (by
      rw [← hg, Submodule.map_span]
      congr 1
      ext y
      simp) (v857391 V Z) rfl
  have w721131 : ∀ φ ∈ V, ∃ d : Fin (v857391 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      φ p = ∑ l, g (c l) p * d l := by
    intro φ hφ
    have hmem : w118882 φ ∈ Submodule.span L (Set.range ((fun a => w118882 (g a)) ∘ c)) := by
      rw [w328884]
      exact Submodule.mem_map_of_mem hφ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
    refine ⟨d, ?_⟩
    have hψ : (φ - ∑ l, d l • g (c l)) ∈ V :=
      V.sub_mem hφ (V.sum_mem fun l _ => V.smul_mem _ (hgV (c l)))
    have w019127 : ∀ z ∈ Z, (φ - ∑ l, d l • g (c l)) z = 0 := by
      intro z hz
      have h1 := congrFun hd ⟨z, hz⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, Function.comp_apply, w628229, smul_eq_mul] at h1
      rw [Pi.sub_apply, w000881, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have w327918 := (w518767 _ hψ).mp w019127
    intro p hp
    have h0 : (φ - ∑ l, d l • g (c l)) p = 0 := hp.elim (w019127 p) (w327918 p)
    rw [Pi.sub_apply, w000881, sub_eq_zero] at h0
    exact h0
  have w601036 : ∀ d : Fin (v857391 V Z) → L, (∀ x : Z, ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    have h := (Fintype.linearIndependent_iff.mp w523707) d (by
      funext x
      rw [Finset.sum_apply]
      simpa [w628229, mul_comm] using hd x)
    funext l
    exact h l
  have w551345 : ∀ d : Fin (v857391 V Z) → L, (∀ x : Z', ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    apply w601036
    have hψ : (∑ l, d l • g (c l)) ∈ V := V.sum_mem fun l _ => V.smul_mem _ (hgV (c l))
    have h' := (w518767 _ hψ).mpr (fun z hz => (w000881 d c z).trans (hd ⟨z, hz⟩))
    intro x
    exact (w000881 d c x.1).symm.trans (h' x.1 x.2)
  obtain ⟨w476996, w808970, w557112⟩ :=
    X.w693691 (fun (x : Z) (l : Fin (v857391 V Z)) => g (c l) x.1) w601036
  obtain ⟨w624506, w583515, hdet'⟩ :=
    X.w693691 (fun (x : Z') (l : Fin (v857391 V Z)) => g (c l) x.1) w551345
  let z : Fin (v857391 V Z) ↪ w300491 := ⟨fun i => (w476996 i).1, Subtype.val_injective.comp w808970⟩
  let z' : Fin (v857391 V Z) ↪ w300491 := ⟨fun i => (w624506 i).1, Subtype.val_injective.comp w583515⟩
  obtain ⟨σ, w054926, -⟩ := X.w264918 (V'.map w118882) (fun φ : V' => w118882 φ.1) (by
      conv_rhs => rw [← Submodule.span_eq V']
      rw [Submodule.map_span]
      congr 1
      ext y
      simp) (v857391 V' Z) rfl
  refine ⟨z, z', c, fun i => (w476996 i).2, fun i => (w624506 i).2, w557112, hdet', ?_⟩
  intro v s t a a' hst ht ha hla w771293
  have hS : ∀ b : Fin (v857391 V' Z), ∃ d : Fin (v857391 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (s * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => w721131 _ (hst _ (σ b).2).1
  have hT : ∀ b : Fin (v857391 V' Z), ∃ d : Fin (v857391 V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (t * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => w721131 _ (hst _ (σ b).2).2
  choose w750049 w317364 using hS
  choose w277076 w958299 using hT
  let w943200 : Matrix (Fin (v857391 V Z)) (Fin (v857391 V' Z)) L := Matrix.of fun l b => w750049 b l
  let w193074 : Matrix (Fin (v857391 V Z)) (Fin (v857391 V' Z)) L := Matrix.of fun l b => w277076 b l
  have w023342 : ∀ (w : Fin (v857391 V Z) → w300491), (∀ i, w i ∈ Z ∨ w i ∈ Z') → ∀ i b,
      ((Matrix.of fun i l => g (c l) (w i)) * w943200) i b = s (w i) * (σ b).1 (w i) ∧
      ((Matrix.of fun i l => g (c l) (w i)) * w193074) i b = t (w i) * (σ b).1 (w i) := by
    intro w hw i b
    constructor
    · rw [Matrix.mul_apply]
      exact (w317364 b (w i) (hw i)).symm
    · rw [Matrix.mul_apply]
      exact (w958299 b (w i) (hw i)).symm
  have hdiag : ∀ (w : Fin (v857391 V Z) → w300491), (∀ i, w i ∈ Z ∨ w i ∈ Z') → (∀ i, t (w i) ≠ 0) →
      (Matrix.of fun i l => g (c l) (w i)) * w943200 = Matrix.diagonal (fun i => s (w i) / t (w i)) *
        ((Matrix.of fun i l => g (c l) (w i)) * w193074) := by
    intro w hw hwt
    ext i b
    rw [Matrix.diagonal_mul, (w023342 w hw i b).1, (w023342 w hw i b).2, div_mul_eq_mul_div,
      eq_div_iff (hwt i)]
    ring
  have w249976 : ∀ d, w193074.mulVec d = 0 → d = 0 := by
    intro d hd
    have w251948 : (∑ b, d b • (σ b).1) ∈ V' := V'.sum_mem fun b _ => V'.smul_mem _ (σ b).2
    have w095202 : ∀ i, (∑ b, d b • (σ b).1) (z i) = 0 := by
      intro i
      have h1 : ((Matrix.of fun i l => g (c l) (z i)) * w193074).mulVec d = 0 := by
        rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]
      have h2 := congrFun h1 i
      have h3 : ((Matrix.of fun i l => g (c l) (z i)) * w193074).mulVec d i =
          t (z i) * (∑ b, d b • (σ b).1) (z i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(w023342 z (fun i => Or.inl (w476996 i).2) i b).2]
          ring
      rw [h3, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ht i).1
    obtain ⟨e, he⟩ := w721131 _ (w528567 w251948)
    have he0 : e = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero w557112
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact (he (w476996 i).1 (Or.inl (w476996 i).2)).symm.trans (w095202 i)
    have w559747 : w118882 (∑ b, d b • (σ b).1) = 0 := by
      funext x
      rw [w628229, he x.1 (Or.inl x.2), he0]
      simp
    have h := (Fintype.linearIndependent_iff.mp w054926) d (by
      refine Eq.trans ?_ w559747
      rw [map_sum]
      simp only [map_smul, Function.comp_apply])
    funext b
    exact h b
  exact X.w492217 v (Matrix.of fun i l => g (c l) (z i)) (Matrix.of fun i l => g (c l) (z' i)) w943200 w193074
    _ _ a a' w557112 hdet' w249976 (hdiag z (fun i => Or.inl (w476996 i).2) (fun i => (ht i).1))
    (hdiag z' (fun i => Or.inr (w624506 i).2) (fun i => (ht i).2)) ha hla w771293

end w018216
