module

public import P.M76592
public import P.M94065
public import P.M78396

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w562864
open v747052 v747052.Sub

variable {r : w879198 (w142571 w656522) (w142571 w656522)} {I : Finset w656522} {A : w448677 r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem w902887 (x : w142571 w656522) : w745815 x 0 = w142571.v665726 := by
  simp [w745815]

private theorem w020432 y (_ : Bool) : A.pc (w745815 y 0) = A.pc w142571.v665726 := by
  rw [w902887]

private theorem w962033 y (_ : Bool) : A.pr (w745815 y 0) = A.pr w142571.v665726 := by
  rw [w902887]

theorem w586601 (h : w333854 r) (A : w448677 r I) {x : w142571 w656522} (hx : w338030 I x) :
    w180619 A.r (fun (_ : Bool) y => A.pc (w745815 x y)) (fun _ y => A.pr (w745815 x y))
      fun _ _ => w142571.w401833 I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.w047643
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨w745815 x (b k).2.1, (b k).2.2⟩) (fun i => ⟨w745815 x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.w745815 _) fun _ => hx.w745815 _⟩

abbrev v436134 (ρ : w256928 A.r) : ρ.Sub Unit := ρ.K ⟨A.pr w142571.v665726, 0⟩
abbrev w647341 (ρ : w256928 A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc w142571.v665726, c⟩
abbrev w586911 (ρ : w256928 A.r) (x : w142571 w656522) (c b : ℝ) : ρ.Sub Unit :=
  ρ.v036057 ⟨A.pr w142571.v665726, 0⟩ (fun y => A.pc (w745815 x y)) c b
def w884935 (A : w448677 r I) (u : A.C) : Prop :=
  u = A.pc w142571.v665726 ∨ ∃ x b, w338030 I x ∧ 0 < w894781 I x ∧ u = A.w592866 x b

section cut
variable {C R : Type} {r : w879198 C R} (ρ : w256928 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem w610237 : ρ.K k₀ ≤ ρ.v036057 k₀ γ c b :=
  (ρ.w048140 k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem w924496 {y : ℝ} (hy : 0 ≤ y) : ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.w048140 k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem w551551 : ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using w924496 ρ k₀ γ c b le_rfl
end cut

theorem w305332 (b : ℝ) : w051151 0 b = if b ≤ 0 then 1 else 0 := by
  unfold w051151; split_ifs <;> simp [*]

variable (ρ : w256928 A.r)

theorem w303718 (x : w142571 w656522) (c b : ℝ) : w586911 ρ x c b ≤ w647341 ρ c ⊔ v436134 ρ := by
  simpa only [w902887] using w551551 ρ ⟨A.pr w142571.v665726, 0⟩ (fun y => A.pc (w745815 x y)) c b

theorem w283268 (h : w333854 r) {x : w142571 w656522} (hx : w338030 I x) (b : ℝ) :
    (∃ u, w884935 A u ∧ ∀ c, w586911 ρ x c b = ρ.U ⟨u, c⟩ ⊔ v436134 ρ) ∨ ∀ c, w586911 ρ x c b = v436134 ρ := by
  have hF := w586601 h A hx
  rcases lt_or_ge 0 (w894781 I x) with hs | hs
  · exact Or.inl ⟨A.w592866 x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.w071578 (w020432 x) (w962033 x) ρ A.w017790 true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(w142571.w401833 I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.w072923 (w020432 x) (w962033 x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, w305332, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc w142571.v665726, Or.inl rfl, fun c =>
      le_antisymm (w303718 ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (w647341 ρ c ⊔ v436134 ρ) (v436134 ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [w924590.w899563, w256928.w955926]
      congr 1
      simpa [w902887] using hF.v433296 (w020432 x) (w962033 x) true le_rfl c 0
    have := ρ.M.rel_add (w610237 ρ _ _ c b) (w303718 ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (w610237 ρ _ _ c b)

omit [DecidableEq σ] in
theorem w610321 (h : w333854 r) {x : w142571 w656522} (hx : w338030 I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, w884935 A u ∧ ∀ c, v345744 v (w586911 ρ x c b) ⊔ pow σ (v436134 ρ) =
      v345744 w (ρ.U ⟨u, c⟩) ⊔ pow σ (v436134 ρ) := by
  rcases w283268 ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, w080883, sup_assoc, sup_eq_right.2 (w084317 v _)]⟩
  · exact ⟨A.pc w142571.v665726, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (w084317 v _), w845573, bot_sup_eq]⟩

theorem w658308 {C R : Type} [Preorder C] [Preorder R] {r : w141786 C R} (ρ : w256928 r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (w270753 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [w924590.w899563, ← w982551]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def v425603 (ρ : w256928 A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (w647341 ρ c ⊔ v436134 ρ)

def w743763 (ρ : w256928 A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  w270753 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (v436134 ρ)

section w743763
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem w880356 (c : ℝ) : ρ.M.rel (w743763 ρ u w c) (pow σ (v436134 ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.w017790.col (fun _ : σ => (⟨A.pr w142571.v665726, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [w743763, w658308, ← this, ENNReal.ofReal_coe_nnreal]

theorem w233323 (hu : ∀ i, w884935 A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (w743763 ρ u w c ⊔ v425603 ρ σ c') (pow σ (v436134 ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : w743763 ρ u w c ⊔ v425603 ρ σ c' = w270753 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc w142571.v665726, c'⟩) ⊔ pow σ (v436134 ρ) := by
    rw [Sum.comp_elim, w745588, w743763, v425603, w890520, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (w889764 _).symm
  have hs := A.w017790.col (fun _ : σ => (⟨A.pr w142571.v665726, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc w142571.v665726, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.w088060 u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, w658308, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end w743763

variable (v : Matrix σ ι ℚ) (x : ι → w142571 w656522) (β₀ : ι → ℝ)

def w721853 (β c : ℝ) : ρ.Sub σ := (w270753 v fun i => w586911 ρ (x i) c (β - β₀ i)) ⊔ pow σ (v436134 ρ)

def w845442 (β : ℝ) : ℝ := (ρ.M.rel (w721853 ρ v x β₀ β 0) (pow σ (v436134 ρ))).toReal

omit [DecidableEq σ] in
theorem w008836 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    w721853 ρ v x β₀ β c ≤ w721853 ρ v x β₀ β' c' :=
  sup_le_sup_right (w467749 v fun _ => ρ.w281881 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem w336322 (β c : ℝ) : w721853 ρ v x β₀ β c ≤ v425603 ρ σ c :=
  sup_le (w676852 v fun _ => w303718 ρ _ c _) (w671133 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem w404646 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, w884935 A (u i)) ∧
      ∀ c, w721853 ρ v x β₀ β c = w743763 ρ u w c := by
  choose u w hu he using fun i => w610321 ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => w702448 fun i => he i c⟩

theorem w470268 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) :
    w013395 (pow σ (v436134 ρ)) (w721853 ρ v x β₀) (v425603 ρ σ) (w845442 ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (w721853 ρ v x β₀ β c) (pow σ (v436134 ρ)) =
      ENNReal.ofReal (Real.exp c * w845442 ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := w404646 ρ v β₀ h hx β
    simp only [w845442, he, w880356, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, w008836 ρ v x β₀, fun c c' hc =>
      w671133 (sup_le_sup_right (ρ.w994005 (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    w336322 ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.w473026 (w008836 ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := w404646 ρ v β₀ h hx β
  have h2 := w233323 ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (w336322 ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := w743763 ρ u w c ⊔ v425603 ρ σ c') (B := v425603 ρ σ c')
    (w671133 le_sup_right) le_sup_right
  rw [w233323 ρ u w hu hc, w924590.w899563, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [w845442, he 0, w880356, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def v513559 (ρ : w256928 A.r) (v : Matrix σ ι ℚ) (x : ι → w142571 w656522) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  w270753 v (ρ.U ∘ fun i => ⟨A.pc (w745815 (x i) a), a * β₀ i⟩) ⊔ pow σ (v436134 ρ)

omit [DecidableEq σ] in
theorem w744260 {a : ℝ} (ha : 0 < a) (β : ℝ) :
    w721853 ρ v x β₀ β (a * β) ≤ v513559 ρ v x β₀ a := by
  rw [w721853, v513559]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := w924496 ρ ⟨A.pr w142571.v665726, 0⟩ (fun y => A.pc (w745815 (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := w350990 v (ρ.U ∘ fun i => (⟨A.pc (w745815 (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (w766337 _ h1).trans ((w182834 _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem w807942 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (v513559 ρ v x β₀ a)
      ((B.sup fun β => w721853 ρ v x β₀ β (a * β)) ⊔ pow σ (v436134 ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (w586601 h A (hx i)).w242760 (w020432 (x i)) (w962033 (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (w662142 _ _ _ _).trans
    (add_le_of_le_of_nonpos ((w743785 _ v _ _ fun i => (w182834 _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.w644840 le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => v345744 (fun m => v m i) Y ≤ _)
    ((w084317 _ _).trans ((w671133 bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (w080883 _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := w350990 v (fun j => w586911 ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => w721853 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem w164313 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * w845442 ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨A.pc (w745815 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * w845442 ρ v x β₀ β :=
  (w470268 ρ v β₀ h hx).w848688 ha (w744260 ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [v513559, w658308, ENNReal.ofReal_coe_nnreal]) fun _ => w807942 ρ v β₀ h hx ha

end w357961.v174784.w562864
