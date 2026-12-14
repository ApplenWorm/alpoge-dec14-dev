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

theorem w902887 (x : w142571 w656522) : w745815 x 0 = w142571.v665726 := ite_eq_left le_rfl

theorem w586601 (h : w333854 r) (A : w448677 r I) {x : w142571 w656522} (hx : w338030 I x) :
    w180619 A.r (fun (_ : Bool) y => A.pc (w745815 x y)) (fun _ y => A.pr (w745815 x y))
      fun _ _ => w142571.w401833 I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.w047643
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨w745815 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨w745815 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.w745815 _) fun _ => hx.w745815 _).trans (hN b a m)⟩

abbrev v436134 (ρ : w256928 A.r) : ρ.Sub Unit := ρ.K ⟨A.pr w142571.v665726, 0⟩
abbrev w647341 (ρ : w256928 A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc w142571.v665726, c⟩
abbrev w586911 (ρ : w256928 A.r) (x : w142571 w656522) (c b : ℝ) : ρ.Sub Unit :=
  ρ.v036057 ⟨A.pr w142571.v665726, 0⟩ (fun y => A.pc (w745815 x y)) c b
def w884935 (A : w448677 r I) (u : A.C) : Prop :=
  u = A.pc w142571.v665726 ∨ ∃ x b, w338030 I x ∧ 0 < w894781 I x ∧ u = A.w592866 x b

section cut
variable {C R : Type} {r : w879198 C R} (ρ : w256928 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem w610237 : ρ.K k₀ ≤ ρ.v036057 k₀ γ c b :=
  (ρ.w048140 k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem w924496 {y : ℝ} (hy : 0 ≤ y) : ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.w048140 k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem w551551 : ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using w924496 ρ k₀ γ c b le_rfl
end cut

theorem w305332 (b : ℝ) : w051151 0 b = if b ≤ 0 then 1 else 0 := by
  rw [w051151]
  split_ifs with hb <;> simp [hb]

variable (ρ : w256928 A.r)

theorem w303718 (x : w142571 w656522) (c b : ℝ) : w586911 ρ x c b ≤ w647341 ρ c ⊔ v436134 ρ := by
  simpa only [w902887] using w551551 ρ ⟨A.pr w142571.v665726, 0⟩ (fun y => A.pc (w745815 x y)) c b

theorem w283268 (h : w333854 r) {x : w142571 w656522} (hx : w338030 I x) (b : ℝ) :
    (∃ u, w884935 A u ∧ ∀ c, w586911 ρ x c b = ρ.U ⟨u, c⟩ ⊔ v436134 ρ) ∨ ∀ c, w586911 ρ x c b = v436134 ρ := by
  have hc : ∀ _ : Bool, A.pc (w745815 x 0) = A.pc w142571.v665726 := fun _ => by rw [w902887]
  have hr : ∀ _ : Bool, A.pr (w745815 x 0) = A.pr w142571.v665726 := fun _ => by rw [w902887]
  rcases (w392374 I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (w586911 ρ x c b) (v436134 ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(w586601 h A hx).w072923 hc hr ρ true c b, ← h₀, Real.sqrt_zero, w305332]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (w303718 ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (w610237 ρ _ _ c b) (w303718 ρ x c b)
      have one := (w586601 h A hx).v433296 hc hr true le_rfl c 0
      rw [w902887] at one
      rw [ρ.M.w899563, ρ.w955926, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (w610237 ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < w894781 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((w586601 h A hx).w071578 hc hr ρ A.w017790 true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem w610321 (h : w333854 r) {x : w142571 w656522} (hx : w338030 I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, w884935 A u ∧
    ∀ c, v345744 v (w586911 ρ x c b) ⊔ pow σ (v436134 ρ) = v345744 w (ρ.U ⟨u, c⟩) ⊔ pow σ (v436134 ρ) := by
  rcases w283268 ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, w080883, sup_assoc, sup_eq_right.2 (w084317 _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, w845573, bot_sup_eq, sup_eq_right.2 (w084317 _ _)]

theorem w658308 {C R : Type} [Preorder C] [Preorder R] {r : w141786 C R} (ρ : w256928 r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (w270753 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.w899563, ← w982551]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def v425603 (ρ : w256928 A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (w647341 ρ c ⊔ v436134 ρ)

def w743763 (ρ : w256928 A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  w270753 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (v436134 ρ)

section w743763
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem w880356 (c : ℝ) : ρ.M.rel (w743763 ρ u w c) (pow σ (v436134 ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [w743763, w658308, ← A.w017790.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem w233323 (hu : ∀ i, w884935 A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (w743763 ρ u w c ⊔ v425603 ρ σ c') (pow σ (v436134 ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : w743763 ρ u w c ⊔ v425603 ρ σ c' = w270753 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc w142571.v665726, c'⟩) ⊔ pow σ (v436134 ρ) := by
    rw [w743763, v425603, w890520, Sum.comp_elim, w745588, ← sup_sup_distrib_right, ← w889764 (w647341 ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc w142571.v665726, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc w142571.v665726, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, w658308, ← ENNReal.ofReal_coe_nnreal, tags, A.w017790.col, A.w088060 u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end w743763

variable (v : Matrix σ ι ℚ) (x : ι → w142571 w656522) (β₀ : ι → ℝ)

def w721853 (β c : ℝ) : ρ.Sub σ := (w270753 v fun i => w586911 ρ (x i) c (β - β₀ i)) ⊔ pow σ (v436134 ρ)

def w845442 (β : ℝ) : ℝ := (ρ.M.rel (w721853 ρ v x β₀ β 0) (pow σ (v436134 ρ))).toReal

omit [DecidableEq σ] in
theorem w008836 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : w721853 ρ v x β₀ β c ≤ w721853 ρ v x β₀ β' c' :=
  sup_le_sup_right (w467749 _ fun _ => ρ.w281881 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem w336322 (β c : ℝ) : w721853 ρ v x β₀ β c ≤ v425603 ρ σ c :=
  sup_le (w676852 _ fun _ => w303718 ρ _ _ _) (w671133 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem w404646 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, w884935 A (u i)) ∧ ∀ c, w721853 ρ v x β₀ β c = w743763 ρ u w c := by
  choose u w hu e using fun i => w610321 ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => w702448 fun i => e i c⟩

theorem w470268 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) :
    w013395 (pow σ (v436134 ρ)) (w721853 ρ v x β₀) (v425603 ρ σ) (w845442 ρ v x β₀) := by
  choose u w hu e using w404646 ρ v β₀ h hx
  have len : ∀ β, w845442 ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [w845442, e, w880356, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (w721853 ρ v x β₀ β c) (pow σ (v436134 ρ)) =
      ENNReal.ofReal (Real.exp c * w845442 ρ v x β₀ β) := fun β c => by rw [len, e, w880356]
  refine ⟨fun _ _ => le_sup_right, w008836 ρ v x β₀, fun c c' hc => ?_, w336322 ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact w671133 (sup_le_sup_right (ρ.w994005 (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.w473026 (w008836 ρ v x β₀ hβ le_rfl) _)
  · have low := w233323 ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (w336322 ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := w233323 ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := v425603 ρ σ c') (w671133 le_sup_right) le_sup_right, ρ.M.w899563, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def v513559 (ρ : w256928 A.r) (v : Matrix σ ι ℚ) (x : ι → w142571 w656522) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  w270753 v (ρ.U ∘ fun i => ⟨A.pc (w745815 (x i) a), a * β₀ i⟩) ⊔ pow σ (v436134 ρ)

omit [DecidableEq σ] in
theorem w744260 {a : ℝ} (ha : 0 < a) (β : ℝ) : w721853 ρ v x β₀ β (a * β) ≤ v513559 ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (w766337 _ (w924496 ρ _ _ _ _ ha.le)).trans ((w182834 _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact w350990 v (ρ.U ∘ fun i => ⟨A.pc (w745815 (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem w807942 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (v513559 ρ v x β₀ a)
      ((B.sup fun β => w721853 ρ v x β₀ β (a * β)) ⊔ pow σ (v436134 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (w586601 h A (hx i)).w242760 (fun _ => by rw [w902887]) (fun _ => by rw [w902887])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [v513559]
  refine (w662142 _ _ _ _).trans ?_
  rw [ρ.M.w644840 le_sup_right, add_zero]
  refine (w743785 _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (w182834 _ _ _).trans (sup_le_sup_right (v750146.2 (Finset.sup_le fun b hb => ?_)) _)
  refine v750146.1 (le_trans ?_ (le_sup (f := fun β => w721853 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (w350990 v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem w164313 (h : w333854 r) (hx : ∀ i, w338030 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * w845442 ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr w142571.v665726, 0⟩) (fun i => ⟨A.pc (w745815 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * w845442 ρ v x β₀ β :=
  (w470268 ρ v β₀ h hx).w848688 ha (w744260 ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((w658308 ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => w807942 ρ v β₀ h hx ha

end w357961.v174784.w562864
