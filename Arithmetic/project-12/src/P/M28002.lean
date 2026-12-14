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

theorem w308263 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem w671802 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem w247648 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (w308263 ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => w308263 ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (w308263 ρ a i)]

theorem w965224 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (w671802 ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => w671802 ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (w671802 ρ b k)]

theorem w507641 (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem w741103 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem w115402 {u u₀ : C} (h : r.w170130 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← w022303 ρ, ← w022303 ρ, w247648, w247648, w507641, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← w507641, w022303]; exact ENNReal.coe_ne_top
  rw [← ρ.M.w899563, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.w899563, ρ.M.w899563] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem w133585 {τ t₀ : R} (h : r.w173425 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← w022303 ρ, ← w022303 ρ, w965224, w965224, w741103, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← w741103, w022303]; exact ENNReal.coe_ne_top
  rw [inf_comm, w983541, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem w325322 (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.w899563, w955926]; exact ENNReal.coe_ne_top

private theorem w836453 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  w244039 ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (w325322 ρ k₀ _)

theorem w048140 : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.v036057 k₀ γ c b) := by
  have h := (w836453 ρ k₀ γ c b).imp fun _ => And.left
  rw [v036057, dite_eq_left h]
  exact h.choose_spec

theorem w924496 {y : ℝ} (hy : 0 ≤ y) : ρ.v036057 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (w048140 ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem w610237 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.v036057 k₀ γ c b :=
  (w048140 ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem w725949 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, w305471⟩ := w836453 ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := w305471 ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(w048140 ρ k₀ γ c b).unique hG]
    exact (ρ.M.w473026 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem w281881 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.v036057 k₀ γ c b ≤ ρ.v036057 k₀ γ c' b' :=
  w610237 ρ k₀ γ c' b' fun y hy => (w924496 ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.w994005 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem w520576 (h : r.w633124) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.v122109 k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.w994005 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.w899563, ρ.M.w899563, w955926, w955926] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.v122109 k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, w141786.v122109,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem w774388 (h : r.w633124) : IsGLB {A | ∃ b' < b, A = ρ.v036057 k₀ γ c b'} (ρ.v036057 k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ w281881 ρ k₀ γ le_rfl hb.le, fun G hG => w610237 ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.v122109 k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.v122109 k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← w520576 ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.w473026 ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((w924496 ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : w256928 r')

theorem w450866 (x : Tag C) :
    w003027 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := w003027.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [w704815, w041185, w972527, w741103] using h

theorem w218503 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : w003027 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using w450866 ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (w450866 ρ k₀ ρ' (x y)).inf ih

private theorem w505725 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) ≤ ε n)
    (w079372 : ∀ n, Y n ⊆ Z n) (w512847 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.v036057 k₀ γ c b) +
      ρ.M.rel (ρ.v036057 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.w644840 (Finset.le_inf fun y hy => w924496 ρ k₀ γ c b (w512847 n y hy)), add_zero]
  exact (ρ.M.w473026 (inf_mono (w079372 n)) _).trans (hY n)

theorem w741517 : w003027 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.v036057 k₀ γ c b) (ρ'.v036057 k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY w305471 using fun n => w725949 ρ k₀ γ c b (pos n)
  choose Y' hY' w040689 using fun n => w725949 ρ' k₀ γ c b (pos n)
  have w512847 : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => w218503 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (w505725 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero w305471
      (fun _ => subset_union_left.trans (subset_insert _ _)) w512847)
    (w505725 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero w040689
      (fun _ => subset_union_right.trans (subset_insert _ _)) w512847)
end cut

end w357961.v174784.w229177
