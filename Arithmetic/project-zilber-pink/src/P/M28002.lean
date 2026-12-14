module

public import P.M14708
public import P.M22381

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w229177
open v747052 v747052.Sub w256928
variable {C R : Type} {r r' : w879198 C R} (ρ : w256928 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w308263 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem w671802 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem w247648 (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [w256928.high, Option.forall]

theorem w965224 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [w256928.low, Option.forall]

theorem w507641 (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [w256928.high]
theorem w741103 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [w256928.low]

theorem w115402 {u u₀ : C} (h : r.w170130 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => w022303 ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [w247648, w507641] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.w899563, ρ.M.w899563] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem w133585 {τ t₀ : R} (h : r.w173425 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => w022303 ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [w965224, w741103] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := w983541 (M := ρ.M.tow924590) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem w836453 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  w244039 ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.w899563, w955926]; exact ENNReal.coe_ne_top)

theorem w048140 :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.v036057 k₀ γ c b) := by
  have h := (w836453 ρ k₀ γ c b).imp fun _ h => h.1
  rw [w256928.v036057, dite_eq_left h]
  exact h.choose_spec

theorem w924496 {y : ℝ} (hy : 0 ≤ y) : ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (w048140 ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem w610237 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.v036057 k₀ γ c b :=
  (w048140 ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem w725949 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := w836453 ρ k₀ γ c b
  obtain ⟨t, w082701, hle⟩ := ht ε hε
  rw [hG.unique (w048140 ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at w082701
  choose! f w029106 hf using w082701
  refine ⟨t.image f, by simpa using w029106,
    (ρ.M.w473026 (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem w281881 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.v036057 k₀ γ c b ≤ ρ.v036057 k₀ γ c' b' :=
  w610237 ρ k₀ γ c' b' fun y hy => (w924496 ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.w994005 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem w520576 (h : r.w633124) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.v122109 k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.w994005 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.v122109 k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.w899563, ρ.M.w899563, w955926, w955926] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, w141786.v122109]
  ring_nf

theorem w774388 (h : r.w633124) :
    IsGLB {A | ∃ b' < b, A = ρ.v036057 k₀ γ c b'} (ρ.v036057 k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact w281881 ρ k₀ γ le_rfl hb'.le,
    fun G hG => w610237 ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.v122109 k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.v122109 k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← w520576 ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.w473026 (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (w924496 ρ k₀ γ c _ hy)) _

variable (ρ' : w256928 r')

theorem w450866 (x : Tag C) :
    w003027 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [w704815, w041185, w972527, w741103] using w003027.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem w218503 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    w003027 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using w450866 ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (w450866 ρ k₀ ρ' (x a)).inf ih

private theorem w505725 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) ≤ ε n)
    (w079372 : ∀ n, Y n ⊆ Z n) (w512847 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) +
      ρ.M.rel (ρ.v036057 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.w644840 (Finset.le_inf fun y hy => w924496 ρ k₀ γ c b (w512847 n y hy)), add_zero]
  exact (ρ.M.w473026 (Finset.inf_mono (w079372 n)) _).trans (hY n)

theorem w741517 : w003027 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.v036057 k₀ γ c b) (ρ'.v036057 k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y w597482 hY using fun n => w725949 ρ k₀ γ c b (hn n)
  choose Y' w590830 hY' using fun n => w725949 ρ' k₀ γ c b (hn n)
  have w512847 (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, w597482 n y hy, w590830 n y hy]
  exact w003027.lim (fun n => w218503 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (w505725 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) w512847)
    (w505725 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) w512847)
end cut

end w357961.v174784.w229177
