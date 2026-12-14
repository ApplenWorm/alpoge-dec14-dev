import P.M45629

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

noncomputable def w215121 (r : ℕ) (G : Z → MvPolynomial Z ℤ) (R : ι → MvPolynomial (Z ⊕ ι) ℤ) :
    Z ⊕ Fin r × ι → MvPolynomial (Z ⊕ Fin r × ι) ℤ :=
  Sum.elim (fun i => rename .inl (G i)) fun v => rename (Sum.map id (Prod.mk v.1)) (R v.2)

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem w672446 {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem w894334 {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔ b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem v930985 (hz : v114827 a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), v739766 (Sum.elim z fun v => x v.1 v.2) w (w215121 r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, v739766 (x j) (fun l => w (.inr (j, l))) (v288850 z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt w672446.1 hi)
    rwa [w215121, Sum.elim_inl, w172535, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [w901450, h2, h3, ← w172535, ← hw (.inr (j, b)) (mt w894334.1 hb), w215121, Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem w461336 (hz : v114827 a G z) (hx : ∀ j, v114827 f (fun b => v288850 z (R b)) (x j)) :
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
private theorem w009388 [Fintype α] [DecidableEq α] (hz : v114827 a G z)
    (hx : ∀ j, v114827 f (fun b => v288850 z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (w573381 : v359387 (Sum.map a (Prod.map id f)) (w215121 r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, v359387 f (fun b => v288850 z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, w349835 (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        w349835 v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (w573381.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (v930985 hz (h0 q) (w573381.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (w573381.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I => ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks 1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (w573381.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j, I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (w573381.dual _ (.inr (j', t))).trans (by simp [hj])) (h1 _ j')) _
  rw [w349835, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem w617106 (h : w299671 e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, v721114 (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, v721114 Sum.isLeft n (R b))
    (hz : v114827 a G z) {x : Fin r → ι → F} (hx : ∀ j, v114827 f (fun b => v288850 z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ v721114 v108763 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (v288850 (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, v359387 f (fun b => v288850 z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (w349835 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hβ : (v108763 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = v108763 := by ext1 (s | s) <;> rfl
  refine (w461682 (n := n) h v108763 (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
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
      have w747348 : ∀ j, w485692 v108763 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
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
