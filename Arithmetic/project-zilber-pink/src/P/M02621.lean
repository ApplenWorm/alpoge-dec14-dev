import P.M86423

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.U
open Matrix Module w581521.L
variable {n m : ℕ} {L : w148367 n} {L' : w148367 m} {D F : w063846} {U W : w508236 D.n}

theorem w943200.v376620 (i : w295602 m ℚ →ₗ[ℚ] w295602 n ℚ) (p : w295602 n ℚ →ₗ[ℚ] w295602 m ℚ) (a : ∀ x, p (i x) = x)
    (b : ∀ x y, ad L ℚ (i x) *ᵥ y = i (ad L' ℚ x *ᵥ p y)) (c : ∀ x y, p (ad L ℚ x *ᵥ y) = ad L' ℚ (p x) *ᵥ p y) :
    w943200 L L' (LinearMap.toMatrix' i) (LinearMap.toMatrix' p) := by
  refine ⟨ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_, fun x => ext_of_mulVec_single fun _ => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, a, b, c, one_mulVec]
theorem w943200.hom {ι π} (s : w943200 D.L F.L ι π) (e : w343542 π *ᵥ D.y₀ = F.y₀) : D.Hom F π := ⟨s.w314679, fun y a => by
  have := w066167 (fun _ => (s.v508012 ℝ).v749107) a
  rwa [show w246276 ℝ π *ᵥ D.y₀ = F.y₀ from e] at this⟩

variable (D) in
def w415322 (U : w508236 D.n) : Prop := ∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem w415322.w619158 (h : w415322 D U) : ∃ W, w415322 D W ∧ IsCompl U W := by
  have o : ∀ x, x ∈ (toBilin' (w825663 D.L ℚ)).orthogonal U ↔ ∀ u ∈ U, u ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun x =>
    forall₂_congr fun u _ => by rw [← toBilin'_apply']
  refine ⟨(toBilin' (w825663 D.L ℚ)).orthogonal U, fun x y a => (o _).2 fun u b => ?_,
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y a => ?_).2 (Submodule.disjoint_def.2 fun x a b => ?_)⟩
  · exact neg_eq_zero.1 ((w519622 x u y).symm.trans ((o y).1 a _ (h x u b)))
  · rwa [toBilin'_apply', w198395, ← toBilin'_apply'] at a
  · by_contra z
    have i := w359305 (L := D.L) (U := ⊤) (V := U) (W := w398963 U) (fun x _ y a => w663332 (h x y a)) D.y₀ w889875
    have t : w178655 D.L D.y₀ *ᵥ w729349 x ∈ w398963 U := by
      rw [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem (w663332 a) (Submodule.smul_mem _ _ (i _ (i _ (w663332 a))))
    have k := w934931 (W := LinearMap.ker (toBilin' (w825663 D.L ℝ) (w729349 x))).2 (fun u c => by
      have : (((u ⬝ᵥ w825663 D.L ℚ *ᵥ x : ℚ)) : ℝ) = 0 := by rw [(o x).1 b u c, Rat.cast_zero]
      rw [LinearMap.mem_ker, toBilin'_apply', w198395, ← this]
      simp [w825663, w729349, dotProduct, mulVec]) t
    have := D.mem.2.dotProduct_mulVec_pos (x := w729349 x) fun e => z (funext fun i => Rat.cast_eq_zero.1 (congrFun e i))
    rw [LinearMap.mem_ker, toBilin'_apply', mulVec_mulVec] at k
    rw [star_trivial, neg_mulVec, dotProduct_neg] at this
    exact this.ne' (neg_eq_zero.2 k)
theorem w415322.w996675 (h : w415322 D U) (h' : w415322 D W) (c : IsCompl U W) : ∃ (F : w063846) (ι : Matrix (Fin D.n) (Fin F.n) ℚ), ∃ π,
    w943200 D.L F.L ι π ∧ w343542 π *ᵥ D.y₀ = F.y₀ ∧ F.n = finrank ℚ U ∧ (∀ x ∈ U, ι *ᵥ π *ᵥ x = x) ∧ (∀ x ∈ W, π *ᵥ x = 0) ∧
      ∀ x, ι *ᵥ x ∈ U := by
  obtain ⟨L', e, he⟩ := w882072 (V := U) (LinearMap.mk₂ ℚ (fun x y : U => ⟨ad D.L ℚ x *ᵥ y, h _ _ y.2⟩)
    (fun x y z => Subtype.ext (by simp [w512220, add_mulVec])) (fun x y z => Subtype.ext (by simp [w758509, smul_mulVec]))
    (fun x y z => Subtype.ext (by simp [mulVec_add])) fun x y z => Subtype.ext (by simp [mulVec_smul]))
    (fun x y => Subtype.ext (w605519 _ _)) fun x y z => Subtype.ext (sub_eq_of_eq_add (v511422 _ _ _))
  let q := U.projectionOnto W c
  have w087246 : ∀ x : U, q x = x := Submodule.projectionOnto_apply_left c
  have w105579 : ∀ x ∈ W, q x = 0 := fun x a => Submodule.projectionOnto_apply_right c ⟨x, a⟩
  have d : ∀ x, ∃ u : U, ∃ w ∈ W, u + w = x := fun x =>
    let ⟨u, a, w, b, e⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    ⟨⟨u, a⟩, w, b, e⟩
  have z : ∀ u : U, ∀ y, ad D.L ℚ u *ᵥ y = ad D.L ℚ u *ᵥ q y := fun u y => by
    obtain ⟨v, w, a, rfl⟩ := d y
    rw [map_add, w087246, w105579 w a, add_zero, mulVec_add, Submodule.disjoint_def.1 c.disjoint _
      (by rw [w605519]; exact neg_mem (h _ _ u.2)) (h' u w a), add_zero]
  have s : w943200 D.L L' _ _ := w943200.v376620 (U.subtype ∘ₗ e.symm.toLinearMap) (e.toLinearMap ∘ₗ q) (fun x => by simp [w087246]) (fun x y => by
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [← he, ← z]) fun x y => by
      obtain ⟨u, w, a, rfl⟩ := d x
      have : q (ad D.L ℚ w *ᵥ y) = 0 := w105579 _ (by rw [w605519]; exact neg_mem (h' _ _ a))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← he, map_add q, w087246, w105579 w a, add_zero, w512220, add_mulVec, this]
      rw [z]
      exact congrArg e (w087246 ⟨_, h _ _ (q y).2⟩)
  refine ⟨⟨_, L', _, (s.v508012 ℝ).v749107 D.mem⟩, _, _, s, rfl, rfl, fun x a => ?_, fun x a => ?_, fun x => ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp [w087246 ⟨x, a⟩]
  · simp [w105579 x a]
  · exact (e.symm x).2

theorem w084852 (hc : Lie.w725101) (h : D.y₀ = 0) {y} (a : y ∈ D.X) : y = 0 := by
  obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y a
  rw [h, mulVec_zero]
theorem w584330 (hc : Lie.w725101) (N : ℕ) : ∀ D : w063846, D.n = N → ∃ S : Set (Σ F : w063846, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
    (∀ p ∈ S, Lie.v114827 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
    ∀ x, (∀ p ∈ S, p.2 *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0 := by
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro D rfl
  by_cases z : D.y₀ = 0
  · exact ⟨∅, Set.finite_empty, fun _ a => a.elim, fun x _ y a => by rw [w084852 hc z a, w611040, zero_mulVec]⟩
  by_cases s : Lie.v114827 D.L
  · refine ⟨{⟨D, 1⟩}, Set.finite_singleton _, ?_, fun x a y _ => ?_⟩
    · rintro _ rfl
      exact ⟨s, z, ⟨by simp, fun y a => by rwa [show (1 : w427199 D.n ℚ).map _ = _ from w261683, one_mulVec]⟩, fun x => ⟨x, one_mulVec x⟩⟩
    · rw [← one_mulVec x, a _ rfl, show w729349 (0 : w295602 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  have p : 0 < D.n := Nat.pos_of_ne_zero fun e => z (funext fun i => (Fin.cast e i).elim0)
  obtain ⟨U, hU⟩ := not_forall.1 fun a => s ⟨p, a⟩
  obtain ⟨i : w415322 D U, hU⟩ := Classical.not_imp.1 hU
  obtain ⟨W, i', c⟩ := i.w619158
  have key : ∀ U W, w415322 D U → w415322 D W → IsCompl U W → U ≠ ⊤ → ∃ S : Set (Σ F : w063846, Matrix (Fin F.n) (Fin D.n) ℚ), S.Finite ∧
      (∀ p ∈ S, Lie.v114827 p.1.L ∧ p.1.y₀ ≠ 0 ∧ D.Hom p.1 p.2 ∧ Function.Surjective p.2.mulVec) ∧
      ∀ u ∈ U, ∀ w ∈ W, (∀ p ∈ S, p.2 *ᵥ (u + w) = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 u = 0 := fun U W i i' c t => by
    obtain ⟨F, ι, π, s, e, f, a, b, -⟩ := i.w996675 i' c
    obtain ⟨S, x1, w838305, w862646⟩ := ih F.n (f ▸ (Submodule.finrank_lt t).trans_eq (finrank_fin_fun ℚ)) F rfl
    refine ⟨(fun p => ⟨p.1, p.2 * π⟩) '' S, x1.image _, ?_, fun u hu w hw k y hy => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨w223984, y2, w501625, w822701⟩ := w838305 p hp
      refine ⟨w223984, y2, ⟨s.w314679.mul w501625.1, fun y hy => ?_⟩, fun x => ?_⟩
      · change w343542 (p.2 * π) *ᵥ y ∈ _
        rw [w932100, ← mulVec_mulVec]
        exact w501625.2 _ ((s.hom e).2 y hy)
      · obtain ⟨v, rfl⟩ := w822701 x
        exact ⟨ι *ᵥ v, by rw [← mulVec_mulVec, s.v361912]⟩
    · have := w862646 (π *ᵥ u) (fun p hp => by
        have := k _ ⟨p, hp, rfl⟩
        rwa [← mulVec_mulVec, mulVec_add π, b w hw, add_zero] at this) _ ((s.hom e).2 y hy)
      have t : ad D.L ℝ y * w343542 ι = w343542 ι * ad F.L ℝ (w343542 π *ᵥ y) := (s.v508012 ℝ).w465623 y
      rw [← a u hu, ← w506176, mulVec_mulVec, t, ← mulVec_mulVec]
      exact (congrArg _ this).trans (mulVec_zero _)
  obtain ⟨S, x1, w838305, w862646⟩ := key U W i i' c (not_or.1 hU).2
  obtain ⟨S', w223984, y2, w501625⟩ := key W U i' i c.symm fun e => (not_or.1 hU).1 (eq_bot_of_isCompl_top (e ▸ c))
  refine ⟨S ∪ S', x1.union w223984, fun p a => a.elim (w838305 p) (y2 p), fun x a y b => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [w969224, mulVec_add, w862646 u hu w hw (fun p k => a p (.inl k)) y b,
    w501625 w hw u hu (fun p k => add_comm u w ▸ a p (.inr k)) y b, add_zero]
theorem v989340 (hc : Lie.w725101) : w024916 := fun D => by
  obtain ⟨S, a, b, c⟩ := w584330 hc _ D rfl
  obtain ⟨m, f, -, rfl⟩ := a.fin_param
  refine ⟨m, fun j => (f j).1, fun j => (f j).2, fun j => ?_, fun x h => c x (Set.forall_mem_range.2 h)⟩
  obtain ⟨x, y, z, w⟩ := b _ ⟨j, rfl⟩
  exact ⟨x, y, z, by rw [Matrix.rank, LinearMap.range_eq_top (f := (f j).2.mulVecLin).2 w, finrank_top, finrank_fin_fun]⟩

structure w878712 (D : w063846) (F : Fin m → w063846) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ) :
    Prop where
  w942729 : ∀ j, w943200 D.L (F j).L (ι j) (π j)
  sum : ∑ j, ι j * π j = 1
  w358304 : ∀ i j, j ≠ i → π i * ι j = 0
  w253539 : ∀ j, w343542 (π j) *ᵥ D.y₀ = (F j).y₀
section
variable {R : Type} [Field R] {k : Fin m → ℕ} {ι : ∀ j, Matrix (Fin n) (Fin (k j)) R} {π : ∀ j, Matrix (Fin (k j)) (Fin n) R}
theorem w383890 (a : ∀ j, π j * ι j = 1) (b : ∀ i j, j ≠ i → π i * ι j = 0) (y : ∀ j, w295602 (k j) R) (i) :
    π i *ᵥ ∑ j, ι j *ᵥ y j = y i := by
  rw [mulVec_sum, Finset.sum_eq_single i (fun j _ d => by rw [mulVec_mulVec, b i j d, zero_mulVec]) (by simp),
    mulVec_mulVec, a, one_mulVec]
theorem w424715 (e : ∑ j, ι j * π j = 1) (y : w295602 n R) : ∑ j, ι j *ᵥ π j *ᵥ y = y := by
  simp only [mulVec_mulVec, ← sum_mulVec, e, one_mulVec]
theorem w668922 (e : ∑ j, ι j * π j = 1) {x y : w295602 n R} (h : ∀ j, π j *ᵥ x = π j *ᵥ y) : x = y := by
  rw [← w424715 e x, ← w424715 e y]; simp only [h]
theorem w585885 (e : ∑ j, ι j * π j = 1) {c : ℕ} {x y : Matrix (Fin n) (Fin c) R} (h : ∀ j, π j * x = π j * y) : x = y :=
  ext_of_mulVec_single fun _ => w668922 e fun j => by rw [mulVec_mulVec, h, mulVec_mulVec]
end
theorem w611927 (F : Fin m → w063846) : ∃ D ι π, w878712 D F ι π := by
  obtain ⟨L, e, he⟩ := w882072 (V := ∀ j, w295602 (F j).n ℚ) (LinearMap.mk₂ ℚ (fun x y j => ad (F j).L ℚ (x j) *ᵥ y j)
    (fun x y z => funext fun j => by simp [w512220, add_mulVec]) (fun x y z => funext fun j => by simp [w758509, smul_mulVec])
    (fun x y z => funext fun j => mulVec_add _ _ _) fun x y z => funext fun j => by simp [mulVec_smul])
    (fun x y => funext fun j => w605519 _ _) fun x y z => funext fun j => sub_eq_of_eq_add (v511422 _ _ _)
  let ι := fun j => LinearMap.toMatrix' (e.toLinearMap ∘ₗ LinearMap.single ℚ (fun j => w295602 (F j).n ℚ) j)
  let π := fun j => LinearMap.toMatrix' (LinearMap.proj (R := ℚ) (φ := fun j => w295602 (F j).n ℚ) j ∘ₗ e.symm.toLinearMap)
  have s : ∀ j, w943200 L (F j).L (ι j) (π j) := fun j => w943200.v376620 _ _ (fun x => by simp) (fun x y => by
    obtain ⟨z, rfl⟩ := e.surjective y
    refine (he _ _).symm.trans (congrArg e (funext fun i => ?_))
    by_cases d : i = j
    · subst d; simp
    · simp [Pi.single_eq_of_ne d, w611040]) fun x y => by
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [← he]
  have t : ∑ j, ι j * π j = 1 := ext_of_mulVec_single fun l => by
    obtain ⟨x, hx⟩ := e.surjective (Pi.single l 1)
    rw [← hx, one_mulVec, sum_mulVec]
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [← map_sum, Finset.univ_sum_single]
  have o : ∀ i j, j ≠ i → π i * ι j = 0 := fun i j d => ext_of_mulVec_single fun l => by
    simp only [ι, π, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    simp [Pi.single_eq_of_ne d.symm]
  have y := w383890 (fun j => ((s j).v508012 ℝ).one) (fun i j d => by rw [← w675402, o i j d, w757076]) fun j => (F j).y₀
  exact ⟨⟨_, L, _, w112785 (fun j => (s j).v508012 ℝ) (by simp only [← w675402, ← w442127, t, w568596]) fun j => (y j).symm ▸ (F j).mem⟩,
    ι, π, s, t, o, y⟩
end w581521.Top.U
