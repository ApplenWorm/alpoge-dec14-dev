import Mathlib
import P.M35202

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open MvPolynomial Finset Filter Topology

noncomputable section

namespace R

variable {ι σ : Type}

theorem w480998 {G : MvPolynomial ι ℝ} {S : Finset ι} (w573381 : G.vars ⊆ S) {x y : ι → ℝ} (h : ∀ i ∈ S, x i = y i) :
    eval x G = eval y G := hom_congr_vars (by ext; simp) (fun i hi _ => by simpa using h i (w573381 hi)) rfl

theorem w670036 {f : ι → MvPolynomial σ ℝ} (hf : ∀ i, (f i).totalDegree ≤ 1) {e : ℕ} {G : MvPolynomial ι ℝ}
    (h : G.totalDegree ≤ e) : (aeval f G).totalDegree ≤ e :=
  (mem_restrictTotalDegree _ _ _).1 (w822656 (restrictTotalDegree σ ℝ) (by simp [mem_restrictTotalDegree])
    (by simp [mem_restrictTotalDegree]) (fun a b x y hx hy => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans
      (add_le_add ((mem_restrictTotalDegree _ _ _).1 hx) ((mem_restrictTotalDegree _ _ _).1 hy)))) f
    (fun i => (mem_restrictTotalDegree _ _ _).2 (hf i)) h)

theorem w206444 (a c : ℝ) (i l : σ) : (C a + C c * X i : MvPolynomial σ ℝ).totalDegree ≤ 1 ∧
    (X i - C c * X l : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  ⟨(totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp))),
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))⟩

theorem w606434 {B : Type} [CommRing B] [Algebra ℝ B] (φ : B →+* ℝ) (f : ι → B) (G : MvPolynomial ι ℝ) :
    φ (aeval f G) = eval (fun i => φ (f i)) G := by
  rw [map_aeval, Subsingleton.elim (φ.comp (algebraMap ℝ B)) (RingHom.id ℝ)]; rfl

theorem w623496 [Fintype ι] [DecidableEq ι] {Q : MvPolynomial ι ℝ} (h0 : Q ≠ 0) {E : ℕ} (h : Q.totalDegree ≤ E) (p : ι → ℝ)
    (l : ι) : ∃ u : ι → Fin (E + 1), {t | eval (fun i => p i + (if i = l then 1 else (u i : ℕ) : ℝ) * t) Q = 0}.Finite := by
  by_contra! n
  refine mul_ne_zero (mt (congrArg (eval (p + 1))) (by simp) : X l - C (p l) ≠ 0) h0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro t0
  simp only [map_sub, eval_X, eval_C] at t0
  have d := w670036 (f := fun i => C (if i = l then x i else p i) + C (if i = l then 0 else x l - p l) * X i)
    (fun i => (w206444 _ _ i i).1) h
  have z := congrArg (eval fun i => (x i - p i) / (x l - p l)) (eq_zero_of_eval_zero_at_prod_finset _
    (fun _ => (range (E + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans d)) fun y hy => by
      choose u hu e using fun i => mem_image.1 (hy i)
      have k := fun t => w606434 (Polynomial.evalRingHom t)
        (fun i => Polynomial.C (p i) + Polynomial.C (if i = l then 1 else (u i : ℝ)) * Polynomial.X) Q
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at k
      have := k (x l - p l)
      rw [Polynomial.eq_zero_of_infinite_isRoot _ ((n fun i => ⟨u i, mem_range.1 (hu i)⟩).mono fun t ht => (k t).trans ht),
        Polynomial.eval_zero] at this
      rw [w606434]
      exact (congrArg (eval · Q) (funext fun i => by split_ifs with c <;> simp [c, e, mul_comm])).trans this.symm)
  rw [w606434, map_zero] at z
  rw [← z]
  exact congrArg (eval · Q) (funext fun i => by split_ifs <;> simp [mul_div_cancel₀ _ t0])

theorem w305471 {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) (p : ι → ℝ) {A : Set ℝ} (hA : A.Finite) :
    ∀ᶠ x in 𝓝 p, φ x ∈ A → φ x = φ p :=
  (hφ.continuousAt.eventually_mem ((hA.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds
    fun h : φ p ∈ A \ {φ p} => h.2 rfl)).mono fun _ h a => by_contra fun b => h ⟨a, b⟩

theorem v532100 [Fintype ι] [DecidableEq ι] {g : w920401.w523590 ι} {Λ J : Finset ι} {p : ι → ℝ} (w : w233083 g Λ p)
    {G R : ι → MvPolynomial ι ℝ} {Q : MvPolynomial ι ℝ} (hG : ∀ j, j ∉ J → (G j).vars ⊆ insert j J) (hR : ∀ j, eval p (R j) ≠ 0)
    (fin : ∀ j, j ∉ J → ∀ x, eval x (R j) ≠ 0 → {v | eval (Function.update x j v) (G j) = 0}.Finite) (hQ : Q.vars ⊆ J)
    (z : ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) → (∀ i, i ∉ Λ → x i = p i) → eval x Q = 0)
    {l : ι} {u : ι → ℝ} (hu : {t | eval (fun i => p i + u i * t) Q = 0}.Finite) :
    ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) → (∀ i ∈ J, x i = p i + u i * (x l - p l)) → x = p := by
  let s : ι → Polynomial (Polynomial ℝ) := fun i => .C (.C (p i) + .C (u i) * .X)
  have up : ∀ j, j ∉ J → ∀ x y : ι → ℝ, (∀ i ∈ J, x i = y i) → ∀ v,
      eval (Function.update x j v) (G j) = eval (Function.update y j v) (G j) := fun j hj x y h v =>
    w480998 (hG j hj) fun i hi => by
      simp only [Function.update_apply]
      split_ifs with c
      exacts [rfl, h i ((mem_insert.1 hi).resolve_left c)]
  have k : ∀ j t v, (aeval (Function.update s j .X) (G j)).evalEval t v =
      eval (Function.update (fun i => p i + u i * t) j v) (G j) := fun j t v => by
    rw [← Polynomial.coe_evalEvalRingHom, w606434]
    exact congrArg (eval · (G j)) (funext fun i => by
      simp only [Function.update_apply]; split_ifs <;> simp [s, Polynomial.evalEval])
  have c1 : ∀ᶠ x in 𝓝 p, ∀ j, eval x (R j) ≠ 0 :=
    eventually_all.2 fun j => (continuous_eval (R j)).continuousAt.eventually_ne (hR j)
  have c2 := w305471 (φ := fun x => x l - p l) (by fun_prop) p hu
  have w915672 := eventually_all.2 fun j : {j // j ∉ J} => w305471 (φ := fun x => x j.1) (by fun_prop) p (fin j j.2 p (hR j))
  filter_upwards [w fun j => if j ∈ J then .X - s j else aeval (Function.update s j .X) (G j), z, c1, c2, w915672]
    with x a b c d e w586492 g1 g2
  have off := a w586492 ⟨x l - p l, fun j hj => by
    split_ifs with h
    · exact ⟨by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact Polynomial.X_sub_C_ne_zero _, by simp [s, Polynomial.evalEval, g2 j h]⟩
    · refine ⟨fun h0 => Set.infinite_univ ((fin j h x (c j)).subset fun v _ => ?_), ?_⟩
      · rw [Set.mem_setOf_eq, up j h x _ g2, ← k, ← Polynomial.map_evalRingHom_eval, h0, Polynomial.eval_zero]
      · rw [k, ← up j h x _ g2, Function.update_eq_self, g1 j hj h]⟩
  have t0 : x l - p l = p l - p l := d (by rw [← w480998 hQ g2, b w586492 g1 off])
  have w644019 : ∀ i ∈ J, x i = p i := fun i hi => by rw [g2 i hi, t0, sub_self, mul_zero, add_zero]
  refine funext fun j => by_contra fun ne => ne (e ⟨j, mt (w644019 j) ne⟩ ?_)
  rw [← up j (mt (w644019 j) ne) x p w644019, Function.update_eq_self,
    g1 j (by_contra fun h => ne (off j h)) (mt (w644019 j) ne)]

theorem w381272 (al : w920401.w655437) (hy : w920401.w001650) {c : ℕ} (K : w920401.w263970 c) [Fintype ι] [DecidableEq ι] {S S' e D : ℕ}
    {L : List (w920401.w523590 ι)} {g : w920401.w523590 ι} {J N : Finset ι} {l : ι} {u : ι → ℕ} {T E : ℝ} {G : ι → MvPolynomial ι ℝ}
    {P : Finset (ι → ℝ)} (ok : K.ok S L) (hg : g ∈ w920401.W L ^ S) (hT : 1 ≤ T) (hl : l ∈ J) (he : 1 ≤ e) (s1 : 2 * S + 1 ≤ S')
    (s2 : 2 * D ≤ S') (w624511 : (2 * e) ^ J.card ^ 2 ≤ S') (hG : ∀ j ∈ N, (G j).totalDegree ≤ D) (hu : ∀ i, u i + 1 ≤ E)
    (hP : ∀ p ∈ P, g p = 0 ∧ (∀ j ∈ N, eval p (G j) = 0) ∧ (∀ i ∈ J, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) ∧ ∀ᶠ x in 𝓝 p, g x = 0 →
      (∀ j ∈ N, eval x (G j) = 0) → (∀ i ∈ J, x i = p i + (if i = l then 1 else u i : ℝ) * (x l - p l)) → x = p) :
    ∃ P', w920401.v932501 (w920401.w731930 (J.card + c + 2) S' * (E * T) ^ (8 * (J.card : ℝ) ^ 2 / e)) P P' ∧
      w920401.w511861 ((2 * e) ^ J.card) J P' := by
  classical
  obtain ⟨w306891, -, -, -, w594483, -⟩ := K.out ok
  let a : ι → Option (ι ⊕ ι) := some ∘ .inl
  let b : ι → Option (ι ⊕ ι) := some ∘ .inr
  have bi : Function.Injective b := (Option.some_injective _).comp Sum.inr_injective
  let v : ι → ℝ := fun i => if i = l then 0 else u i
  let em : (ι → ℝ) → Option (ι ⊕ ι) → ℝ := fun p o => o.elim 0 (Sum.elim p fun i => p i - v i * p l)
  have w070244 : Function.Injective em := fun p q h => funext fun i => congrFun h (a i)
  let Γ : MvPolynomial (Option (ι ⊕ ι)) ℝ :=
    ∑ j ∈ N, rename a (G j) ^ 2 + (∑ i, (X (b i) - (X (a i) - C (v i) * X (a l))) ^ 2 + X none ^ 2)
  have w618849 : ∀ x, eval x Γ = ∑ j ∈ N, eval (x ∘ a) (G j) ^ 2 + (∑ i, (x (b i) - (x (a i) - v i * x (a l))) ^ 2 + x none ^ 2) :=
    fun x => by simp [Γ, eval_rename]
  have w175595 : ((J.erase l).image b).card + 1 = J.card := by rw [card_image_of_injective _ bi, card_erase_add_one hl]
  have w997307 : insert (b l) ((J.erase l).image b) = J.image b := by rw [← image_insert, insert_erase hl]
  have w926895 : 1 ≤ E := le_trans (by simp) (hu l)
  have m1 := ((al.1 _ _ 0 S).2.1 (L.map (w920401.pull b))).1 ((al.1 ι L 0 S).2.2.1 _ a g hg)
  obtain ⟨P', ⟨p1, p2⟩, G', w586492, g1, g2, w731638⟩ := hy c K _ S' e _ (w920401.pull a g * w920401.pull a g + fun x => eval x Γ)
    ((J.erase l).image b) (b l) (E * T) (P.image em) ((K.out w594483).2.2.2.1 _ s1)
    (add_mem ((al.1 _ _ 0 (S + S)).1 S' (by omega) (by rw [pow_add]; exact Submodule.mul_mem_mul m1 m1))
      ((al.1 _ _ 0 S').2.2.2.2.1 Γ ((totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun j hj =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left 2 ((totalDegree_rename_le _ _).trans (hG j hj))).trans s2))
        ((totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun i _ => (totalDegree_pow _ _).trans
          ((Nat.mul_le_mul_left 2 ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (w206444 0 _ _ _).2))).trans
            (by omega))) (by rw [totalDegree_X_pow]; omega)))))))
    (fun x => add_nonneg (mul_self_nonneg _) ((w618849 x).ge.trans' (by positivity))) (one_le_mul_of_one_le_of_one_le w926895 hT)
    (by simp [bi.eq_iff]) he (w175595 ▸ w624511) (forall_mem_image.2 fun p hp => by
      obtain ⟨w087246, w105579, w358612, w862949⟩ := hP p hp
      refine ⟨?_, ?_, w997307 ▸ forall_mem_image.2 fun i hi => ?_⟩
      · change g p * g p + eval (em p) Γ = 0
        rw [w618849, w087246, sum_eq_zero fun j hj => by rw [show em p ∘ a = p from rfl, w105579 j hj, zero_pow two_ne_zero]]
        simp [em, a, b]
      · filter_upwards [((continuous_pi fun i => continuous_apply (a i) :
          Continuous fun x : Option (ι ⊕ ι) → ℝ => x ∘ a).tendsto (em p)).eventually w862949] with x h z k
        change g (x ∘ a) * g (x ∘ a) + eval x Γ = 0 at z
        rw [w618849, add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (by positivity), add_eq_zero_iff_of_nonneg (by positivity)
          (by positivity), add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
          sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at z
        simp only [sq_eq_zero_iff, mul_self_eq_zero, sub_eq_zero] at z
        have := congrFun (h z.1 z.2.1 fun i hi => by
          split_ifs with c
          · rw [c]; ring
          · have := (z.2.2.1 i (mem_univ i)).symm.trans (k _ (mem_image_of_mem b (mem_erase.2 ⟨c, hi⟩)))
            simp only [em, b, v, if_neg c, Function.comp, Option.elim, Sum.elim_inr] at this ⊢
            linarith)
        refine funext ?_
        rintro (_ | i | i)
        exacts [z.2.2.2, this i, (z.2.2.1 i (mem_univ i)).trans (congrArg₂ (· - v i * ·) (this i) (this l))]
      · obtain ⟨r1, k, r2⟩ := w358612 i hi
        obtain ⟨w080042, k', w773159⟩ := w358612 l hl
        have v0 : 0 ≤ v i ∧ v i + 1 ≤ E := by simp only [v]; split_ifs; exacts [by simpa using w926895, ⟨by simp, hu i⟩]
        refine ⟨(abs_sub _ _).trans ?_, k - (if i = l then 0 else u i) * k', by simp [em, b, v, r2, w773159]⟩
        rw [abs_mul, abs_of_nonneg v0.1]
        nlinarith [mul_le_mul_of_nonneg_left w080042 v0.1, v0.2])
  obtain ⟨P', w087246, rfl⟩ := subset_image_iff.1 p1
  rw [card_image_of_injective _ w070244, card_image_of_injective _ w070244, ← Nat.cast_add_one, w175595,
    show ((J.erase l).image b).card + c + 3 = J.card + c + 2 by omega] at p2
  rw [w997307] at g2
  obtain ⟨G', rfl⟩ := exists_rename_eq_of_vars_subset_range G' (fun i : J => b i) (bi.comp Subtype.val_injective)
    fun o ho => (mem_image.1 (g2 o ho)).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
  refine ⟨P', ⟨w087246, p2⟩, rename Subtype.val (aeval (fun i : J => (X i - C (v i) * X ⟨l, hl⟩ : MvPolynomial J ℝ)) G'),
    (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 fun z => w586492 ?_,
    (totalDegree_rename_le _ _).trans (w670036 (fun i => (w206444 0 _ _ _).2) (le_trans ?_ (w175595 ▸ g1))),
    fun i hi => (mem_vars_rename _ _ hi).elim fun s e => e.2 ▸ s.2, fun p hp => ?_⟩
  · rw [show G' = 0 from MvPolynomial.funext fun y => ?_, map_zero]
    have := congrArg (eval fun i : J => y i + v i * y ⟨l, hl⟩) z
    rw [w606434] at this
    simpa [v] using this
  · have : Nonempty J := ⟨⟨l, hl⟩⟩
    obtain ⟨r, hr⟩ := Function.Injective.hasLeftInverse (f := fun i : J => b i) (bi.comp Subtype.val_injective)
    have := totalDegree_rename_le r (rename (fun i : J => b i) G')
    rwa [rename_rename, hr.comp_eq_id, rename_id_apply] at this
  · rw [eval_rename, w606434, ← w731638 _ (mem_image_of_mem _ hp), eval_rename]
    exact congrArg (eval · G') (funext fun i => by simp [em, b])

end R

end

end w510821
