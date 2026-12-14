import P.M19748
import P.M19596

section

open w403962.v050459
namespace w974679

open MvPolynomial NumberField Height Module Function Set

variable {ι : Type} {e : ℕ → ℕ}

theorem w614806 [Fintype ι] {n : ℕ} (hn : Fintype.card ι ≤ n) (a : ℕ) :
    ∃ S : Finset (MvPolynomial ι ℤ), S.card ≤ (2 * a + 1) ^ (a + 1) ^ n ∧
      ∀ H : MvPolynomial ι ℤ, H.totalDegree ≤ a → (∀ α, (H.coeff α).natAbs ≤ a) → H ∈ S := by
  classical
  let m : (ι → Fin (a + 1)) → ι →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)
  have hm : Injective m := fun β γ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
  refine ⟨(Fintype.piFinset fun _ : ι → Fin (a + 1) => Finset.Icc (-(a : ℤ)) a).image
    fun c => ∑ β, monomial (m β) (c β), Finset.card_image_le.trans ?_, fun H hd hc => ?_⟩
  · have h1 : (Finset.Icc (-(a : ℤ)) a).card = 2 * a + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Finset.prod_const, h1, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hn)
  · refine Finset.mem_image.2 ⟨fun β => H.coeff (m β), Fintype.mem_piFinset.2 fun β => ?_, ?_⟩
    · have := hc (m β)
      rw [Finset.mem_Icc]
      omega
    · ext α
      rw [coeff_sum]
      simp only [coeff_monomial]
      by_cases hα : ∃ β, m β = α
      · obtain ⟨β, rfl⟩ := hα
        simp [hm.eq_iff]
      · rw [Finset.sum_eq_zero fun β _ => ite_eq_right fun h => hα ⟨β, h⟩]
        by_contra h0
        have hs : α ∈ H.support := mem_support_iff.2 (Ne.symm h0)
        have hi : ∀ i, α i < a + 1 := fun i =>
          Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree H i)).trans
            hd)
        exact hα ⟨fun i => ⟨α i, hi i⟩, Finsupp.ext fun i => rfl⟩

theorem w427106 (e : ℕ → ℕ) (t n : ℕ) : n ≤ (v791119 e)^[t] n := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.trans (by unfold v791119; omega)

theorem w162517 (e : ℕ → ℕ) (n : ℕ) : n ≤ bound e n := w427106 e _ n

theorem w931091 (he : Computable e) : Computable (bound e) := by
  have hs : Computable (v791119 e) := by
    unfold v791119
    fun_prop
  exact w470174.w976327 (h := fun (_ : ℕ) x => v791119 e x) (n := fun n : ℕ =>
    n + 1) (g := fun n : ℕ => n)
    (hs.comp Computable.snd) Computable.succ Computable.id

end w974679

end

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem w319253 {ι ι' : Type} [Finite ι] [Finite ι'] {x : ι → F} {y : ι' → F}
    (h : ∀ l, ∃ m, x l = y m) : logHeight x ≤ logHeight y := by
  choose φ hφ using h
  rw [show x = y ∘ φ from funext hφ]
  exact logHeight_comp_le φ y

theorem w461682 (h : w299671 e C) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι →
      MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, v721114 β n (ρ l)) {x : ι → F} (hx : v114827 f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v721114 (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v,
      v359387 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => w349835 v I.1) ≤ ∑ s,
        w485692 β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b,
          w485692 β x b + C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      v739766 x (w ∘ E.symm) (ρ l) := fun w l => (w172535 E.symm (x ∘ E) w (ρ l)).trans (by
        rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have w557112 : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, w344452⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ =>
        F) (⟨l, hl⟩ : {l // l ∉ range f}), ← w344452]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 w557112.isUnit) fun i =>
      -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m,
    Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, w485692 (β ∘ E) (x ∘ E) b ≤ w485692 β x b := fun b =>
    w319253 fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => w723486 id (fun l => by simp) E.symm.injective (hρ i i.2)) F (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) w557112 (fun _ _ =>
      rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩,
      le_trans ?_ (hI.trans ?_)⟩
  · refine w319253 fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

end w974679

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

noncomputable def w215121 (r : ℕ) (G : Z → MvPolynomial Z ℤ) (R : ι → MvPolynomial (Z ⊕ ι) ℤ) :
    Z ⊕ Fin r × ι → MvPolynomial (Z ⊕ Fin r × ι) ℤ :=
  Sum.elim (fun i => rename .inl (G i)) fun v => rename (Sum.map id (Prod.mk v.1)) (R v.2)

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem w672446 {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem w894334 {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔
    b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem v930985 (hz : v114827 a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), v739766 (Sum.elim z fun v =>
      x v.1 v.2) w (w215121 r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, v739766 (x j) (fun l =>
      w (.inr (j, l))) (v288850 z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt w672446.1 hi)
    rwa [w215121, Sum.elim_inl, w172535, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by
    ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [w901450, h2, h3, ← w172535, ← hw (.inr (j, b)) (mt w894334.1 hb), w215121,
    Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
theorem w461336 (hz : v114827 a G z) (hx : ∀ j, v114827 f (fun b => v288850 z (R b)) (x j)) :
    v114827 (Sum.map a (Prod.map id f)) (w215121 r G R) (Sum.elim z fun v => x v.1 v.2) where
  zero := by
    rintro (i | ⟨j, b⟩) hl
    · exact (aeval_rename _ _ _).trans (hz.zero i (mt w672446.2 hl))
    · rw [← (hx j).zero b (mt w894334.2 hl), w428452, w215121, Sum.elim_inr, aeval_rename]
      congr 2
      ext (i | l) <;> rfl
  unique w h0 hw := by
    obtain ⟨h1, h2⟩ := v930985 hz (fun s => h0 (.inl s)) hw
    ext (i | ⟨j, l⟩)
    · exact congrFun h1 i
    · exact congrFun ((hx j).unique _ (fun s => h0 (.inr (j, s))) (h2 j)) l

omit [NumberField F] in
theorem w009388 [Fintype α] [DecidableEq α] (hz : v114827 a G z)
    (hx : ∀ j, v114827 f (fun b => v288850 z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (w573381 : v359387 (Sum.map a (Prod.map id f)) (w215121 r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, v359387 f (fun b => v288850 z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, w349835 (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        w349835 v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (w573381.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (v930985 hz (h0 q) (w573381.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (w573381.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I =>
    ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks
    1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (w573381.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j,
        I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (w573381.dual _ (.inr (j', t))).trans (by
          simp [hj])) (h1 _ j')) _
  rw [w349835, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem w617106 (h : w299671 e C) (hf : Injective f) {α : Type} [Fintype α] {a : α →
    Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, v721114 (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, v721114 Sum.isLeft n (R b))
    (hz : v114827 a G z) {x : Fin r → ι → F} (hx : ∀ j, v114827 f (fun b => v288850 z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ v721114 v108763 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (v288850 (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, v359387 f (fun b => v288850 z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (w349835 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j,
        logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hβ : (v108763 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = v108763 := by
    ext1 (s | s) <;> rfl
  refine (w461682 (n := n) h v108763 (ha.sumMap (injective_id.prodMap hf)) (by
    simpa using hn) ?_
    (w461336 hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact w723486 (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt w672446.2 hl))
    · exact w723486 (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt w894334.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, w428452, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, w573381, hI⟩
    obtain ⟨h1, h2⟩ := w009388 hz hx w573381
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact w319253 fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [w349835, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have w277002 : w485692 v108763 (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        w319253 (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have w747348 : ∀ j, w485692 v108763 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) :=
        fun j =>
        w319253 (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => w277002).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => w747348 j).trans_eq (by simp)
      · exact w747348 j

end w974679

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
theorem w474816 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : v114827 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    v114827 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, w172535, v739766, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have w403622 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => w403622 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [w403622])

private theorem w035018 (h : w299671 e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, v114827 f (fun b => v288850 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, v359387 f (fun b => v288850 z (R b)) x v →
        η ≤ logHeight (w349835 v)) {T : ℕ} (hd : v527894 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, v721114 Sum.isLeft n (R b)) → (∀ i ∉ A, v721114 (fun _ => ()) n (G i)) →
      v114827 (Subtype.val : A → Z) G z → (v791119 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : v791119 e n ≤ T := (w427106 e t _).trans hT
  have hs : n ≤ v791119 e n := w427106 e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ v721114 v108763 (e n) H ∧
    v288850 (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, w333658⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := w124884 h0
      (by simpa using w723486 (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) w333658
    obtain ⟨G', h4, h5, s, w911673⟩ := w677534 h1 h2 h3
    refine ih (v791119 e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => w920146 (hR b hb) hs) (fun i hi => ?_) (w474816 hz h5 w911673) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact w723486 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (w920146 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact w920146 (hG i (by simpa [his] using hi)) hs
  have w142865 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := w614806 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add w142865 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, w713276⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ v721114 v108763 (e n) H).image (v288850 (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (w575287 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, w011285.v288850 _ this.2.1⟩)
  obtain ⟨H, h0, hH, w333658⟩ | ⟨v, w573381, hI⟩ := w617106 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd w333658 (w713276 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η ≤ ∑ j, logHeight (w349835 (v j)) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ _ η fun j _ => (hP _ (hx j)).2.2 _ (w573381 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have w911673 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold v791119; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 w911673) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 w142865) h3,
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))]

theorem w291410 (h : w299671 e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, v721114 Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, v114827 f (fun b => v288850 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, v359387 f (fun b => v288850 z (R b)) x v →
        η ≤ logHeight (w349835 v)) (hd : v527894 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + (r * Fintype.card σ + 1) * μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  w035018 h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end w974679
