module
public import P.M56592
public import P.M71081
public import P.M83490

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial

namespace w812110

section Values
variable {K F : Type} [Field K] [Field F]

private lemma v939105 (z : w439130.V.v294081 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [w439130.V.v294081.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma v511997 (z : w439130.V.v294081 K F) : z.val 1 = 1 := by
  simp only [w439130.V.v294081.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma v422543 (z : w439130.V.v294081 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← v511997 z, ← mul_inv_cancel₀ h0, v939105 z hx hx', h, zero_mul] : (1 : F) = 0)

private lemma v767216 (z : w439130.V.v294081 K F) : z.val 0 = 0 := by
  simp only [w439130.V.v294081.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma v009364 (z : w439130.V.v294081 K F) (n : ℕ) : z.val (n : K) = n := by
  have h : (n : K) ∈ z.A := natCast_mem z.A n
  simp only [w439130.V.v294081.val, h, dite_true]
  rw [show (⟨(n : K), h⟩ : z.A) = (n : z.A) from Subtype.ext (by simp), map_natCast]

private lemma w921950 {k σ : Type} [Field k] [Algebra k K] (z : w439130.V.v294081 K F)
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {x : σ → K} (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial σ k) :
    aeval x p ∈ z.A ∧
      z.val (aeval x p) = eval₂ (z.φ.comp ((algebraMap k K).codRestrict z.A hk)) (fun l => z.val (x l)) p := by
  set xA : σ → z.A := fun l => ⟨x l, hx l⟩
  have h1 : ((eval₂ ((algebraMap k K).codRestrict z.A hk) xA p : z.A) : K) = aeval x p := by
    rw [aeval_def]
    exact eval₂_comp_left z.A.subtype _ xA p
  have h2 := eval₂_comp_left z.φ ((algebraMap k K).codRestrict z.A hk) xA p
  have w573381 : ∀ y : z.A, z.val y = z.φ y := fun y => by simp [w439130.V.v294081.val]
  refine ⟨h1 ▸ (eval₂ _ xA p).2, ?_⟩
  rw [← h1, w573381, h2]
  exact congrArg (fun y => eval₂ _ y p) (funext fun l => (w573381 (xA l)).symm)

end Values

private lemma w479658 {k F σ : Type} [Field k] [Field F] [NumberField F] (w : FinitePlace F)
    (φ : k →+* F) (p : MvPolynomial σ k) (y : σ → F) (hc : ∀ m, w (φ (p.coeff m)) ≤ 1) (hy : ∀ l, w (y l) ≤ 1) :
    w (eval₂ φ y p) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine w306279.w266678 w _ _ zero_le_one fun m _ => ?_
  rw [map_mul]
  have w295639 : w (∏ l ∈ m.support, y l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hy l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) w295639

private lemma w892398 {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ c ∈ S, IsIntegral ℤ ((R : k) * c) := by
  classical
  have w083233 : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨R, hR, hRS⟩ := ih
    obtain ⟨d, hd, hda⟩ := w306279.w778337 (F := k) a
    refine ⟨d * R, Nat.mul_pos hd hR, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((d * R : ℕ) : k) * c = (R : k) * ((d : k) * c) := by push_cast; ring
      rw [e]
      exact (w083233 R).mul hda
    · have e : ((d * R : ℕ) : k) * c = (d : k) * ((R : k) * c) := by push_cast; ring
      rw [e]
      exact (w083233 d).mul (hRS c hc)

private lemma w371872 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (w001209 : F) (hf : w001209 ≠ 0) (g d : ι₀ → F) (hP : ∀ i, g i ≠ 0 → P i) (hg : ∀ i, w (g i) ≤ 1)
    (hgd : ∀ i, w (g i) ≤ w (d i)) (N : ℝ) (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w w001209) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim w001209 g)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / w001209)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => w001209) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w w001209 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim w001209 g)) := (Set.finite_range _).bddAbove
  have hSM : w w001209 ≤ ⨆ j : Option ι₀, w (j.elim w001209 g) := le_ciSup hbdd none
  by_cases hc : ∃ i, w w001209 < w (g i)
  · obtain ⟨i, hi⟩ := hc
    have w998494 : w (g i) ≤ ⨆ j : Option ι₀, w (j.elim w001209 g) := le_ciSup hbdd (some i)
    obtain ⟨j₀, w095346⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim w001209 g))
    cases j₀ with
    | none =>
      change w w001209 = _ at w095346
      exact absurd hi (not_lt.2 (w998494.trans w095346.ge))
    | some i₀ =>
      change w (g i₀) = _ at w095346
      have w931902 : 0 < ⨆ j : Option ι₀, w (j.elim w001209 g) := hS.trans (hi.trans_le w998494)
      have w588167 : (⨆ j : Option ι₀, w (j.elim w001209 g)) ≤ w (d i₀) := by rw [← w095346]; exact hgd i₀
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at w095346
        linarith
      have w579870 : 0 < w (d i₀) := w931902.trans_le w588167
      have w713276 : w w001209 ≠ 1 := by
        have h1 := hi.trans_le w998494
        rw [← w095346] at h1
        exact (h1.trans_le (hg i₀)).ne
      refine ⟨some ⟨i₀, hP i₀ hg0⟩, ?_⟩
      have hif : ∃ _ : Unit, w w001209 ≠ 1 := ⟨(), w713276⟩
      simp only [Option.elim_some, hif, if_true, map_div₀]
      rw [Real.log_div w579870.ne' hS.ne']
      have := Real.log_le_log w931902 w588167
      linarith
  · push_neg at hc
    have w247499 : (⨆ j : Option ι₀, w (j.elim w001209 g)) ≤ w w001209 := ciSup_le fun j => by
      cases j with
      | none => exact le_rfl
      | some i => exact hc i
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false, sub_zero,
      zero_add, add_zero]
    rw [le_antisymm w247499 hSM]
    linarith

open Classical in
private lemma w312092 {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    w439130.V.w449595 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [w439130.V.w449595]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra w738511
  apply hw
  simp [hc w w738511, hj, hu]

end w812110

open w812110 in
theorem w683749 : w812110 := by
  classical
  intro w114902 w359006 k _ _ r ι ρ hρ ω K _ _ o ξ Φ w217862 b hb w529691 s hs w062432
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  obtain ⟨h, hh⟩ := v768555 Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => w408473 (h i)
  have hδ : ∀ i y, aeval x (δ i y) = Φ.D i (aeval x y) := fun i y => w475676 (Φ.D i) (hh i) y
  obtain ⟨R, w221876, hR⟩ := w892398
    (Finset.univ.biUnion fun i => (δ i s).support.image fun m => (δ i s).coeff m)
  have w797648 : ∀ i m, IsIntegral ℤ ((R : k) * (δ i s).coeff m) := by
    intro i m
    by_cases hm : m ∈ (δ i s).support
    · exact hR _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]
      exact isIntegral_zero
  have w937202 : (R : k) ≠ 0 := by exact_mod_cast w221876.ne'
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => C (R : k) * δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), w309589 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n := by
    intro L _ _ x' hx' h0
    refine w083411 hρ Φ hb w529691 hh hs w062432 L x' hx' (h0 none) fun i => ?_
    have e := h0 (some i)
    simp only [τ, Option.elim_some, map_mul, aeval_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero (algebraMap k L)).2 w937202)
  have h₁ := w359006 k r ι ρ hρ ω K o ξ Φ w217862 b hb w529691 (Option (Fin Φ.n)) τ hcodim
  have h₂ := w114902 k r ι ρ hρ ω K o ξ Φ {i : Fin Φ.n // Φ.D i f ≠ 0} (fun _ => f) Subtype.val fun β => β.2
  refine (h₁.add h₂).mono ({f, f⁻¹} ∪ (Finset.univ.image fun i => Φ.D i f) ∪ Finset.univ.image x) 0
    fun d => ⟨0, fun F _ _ _ z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hfA : f ∈ z.A := hz f (by simp)
  have w794279 : f⁻¹ ∈ z.A := hz f⁻¹ (by simp)
  have hDA : ∀ i, Φ.D i f ∈ z.A := fun i => hz _ (by simp)
  have hxA : ∀ l, x l ∈ z.A := fun l => hz _ (by simp)
  have hfz : z.val f ≠ 0 := v422543 z hfA w794279 hs
  have hRA : ((R : ℕ) : K) ∈ z.A := natCast_mem z.A R
  have hτ : ∀ i, aeval x (τ (some i)) = (R : K) * Φ.D i f := by
    intro i
    simp only [τ, Option.elim_some, map_mul, aeval_C, map_natCast, hδ, f]
  have hg : ∀ i, z.val (aeval x (τ (some i))) = (R : F) * z.val (Φ.D i f) := by
    intro i
    rw [hτ, v939105 z hRA (hDA i), v009364]
  have hinv : z.val f⁻¹ = (z.val f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← v939105 z hfA w794279, mul_inv_cancel₀ hs, v511997])
  have w441784 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := by
    intro i
    rw [div_eq_mul_inv, v939105 z (hDA i) w794279, hinv, div_eq_mul_inv]
  have key : ∀ w ∈ T, ∃ c : Option {i : Fin Φ.n // Φ.D i f ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (c.elim 1 fun β => z.val (Φ.D β.1 f / f))) -
            if ∃ _ : Unit, w (c.elim 1 fun _ => z.val f) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w hw
    have hP : ∀ i, z.val (aeval x (τ (some i))) ≠ 0 → Φ.D i f ≠ 0 := by
      intro i hgi hD
      apply hgi
      rw [hg, hD, v767216, mul_zero]
    have hg1 : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ 1 := by
      intro i
      rw [(w921950 z hk hxA _).2]
      refine w479658 w _ _ _ (fun m => ?_) fun l => hT w hw l
      simp only [τ, Option.elim_some, coeff_C_mul]
      refine w306279.w439816 w ?_
      exact (w797648 i m).map (z.φ.comp ((algebraMap k K).codRestrict z.A hk)).toIntAlgHom
    have hgd : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ w (z.val (Φ.D i f)) := by
      intro i
      rw [hg, map_mul]
      have hw1 : w (R : F) ≤ 1 := w306279.w439816 w
        (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
      exact mul_le_of_le_one_left (apply_nonneg w _) hw1
    obtain ⟨c, hc⟩ := w371872 w (fun i => Φ.D i f ≠ 0) (z.val f) hfz
      (fun i => z.val (aeval x (τ (some i)))) (fun i => z.val (Φ.D i f)) hP hg1 hgd
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c, ?_⟩
    have e1 : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (aeval x (τ (some i)))) := by
      funext j
      cases j <;> rfl
    have e2 : (c.elim 1 fun β => z.val (Φ.D β.1 f / f)) = c.elim 1 fun β => z.val (Φ.D β.1 f) / z.val f := by
      cases c <;> simp [w441784]
    rw [e1, e2]
    exact hc
  choose! c hc using key
  refine ⟨_, ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, fun w => if w ∈ T then c w else none, rfl⟩, le_rfl⟩, ?_⟩
  simp only [zero_mul, add_zero]
  rw [ht, w312092 _ _ (by simp) (by simp) T _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w hw => by simpa only [hw, if_true] using hc w hw

end w387988.w430892
