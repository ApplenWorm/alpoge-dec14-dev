import P.M25250
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w736679
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555 w901613.W
open w955610 (v343061 v159054 w001567)
open w901613.w885523 (w231743 w366016 w219229 Lift w703009 w854589 w028416)
noncomputable section
variable {κ Ω W L σ : Type} [Field κ] [Field Ω] [Field W] [Field L] [Algebra κ Ω] [Algebra κ W] [Algebra κ L]

theorem w255345 [IsAlgClosed κ] [CharZero κ] [Algebra Ω W] [IsScalarTower κ Ω W] {f : v838904 κ 2} {l m : ℕ} {ι : Fin 3 → w704041 Ω 1}
    (hm : ∀ i, (ι i).IsHomogeneous m) (m0 : 0 < m) {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ v749107 ι w = (f.pow l).v987712 (v749107 ι w)) {ψ : v838904 κ 1} {c : W} (hψ : ψ.v987712 w = c • Ψ ∘ w) (w702372 : 0 < l) (d2 : 2 ≤ ψ.d)
    (base : ∀ y : Fin 3 → κ, Base (v749107 ι w) (w 0 / w 1) ((f.pow l).v987712 y) → Base (v749107 ι w) (w 0 / w 1) y) :
    ∃ R, w129986 f l ψ R ∧ (∀ s : Fin 2 → Ω, w430761 R (v749107 ι s) s) ∧ ∀ y : Fin 3 → κ, (∀ s, w430761 R y s) → Base (v749107 ι w) (w 0 / w 1) y := by
  obtain ⟨R, r1, r2⟩ := w083519 (κ := κ) (v749107 ι w) w
  have w247127 := hw.ne_zero 1
  have sp : ∀ P : MvPolynomial w248617 κ, aeval (Sum.elim (v749107 ι w) w) P = 0 → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L]
      [IsScalarTower κ Ω L] (s : Fin 2 → L), aeval (Sum.elim (v749107 ι s) s) P = 0 := fun P h => by
    have e : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L] [IsScalarTower κ Ω L] (s : Fin 2 → L),
        aeval s (aeval (Sum.elim ι X) P : w704041 Ω 1) = aeval (Sum.elim (v749107 ι s) s) P := fun L _ _ _ _ s =>
      (comp_aeval_apply _ ((aeval s : w704041 Ω 1 →ₐ[Ω] L).restrictScalars κ) P).trans (congrArg (aeval · P)
        (_root_.funext fun o => by cases o; exacts [rfl, aeval_X _ _]))
    intro L _ _ _ _ s
    rw [← e, hw.eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have al : ∀ (P : MvPolynomial w248617 κ) (y : Fin 3 → κ), (∀ s : Fin 2 → κ, aeval (Sum.elim y s) P = 0) ↔
      aeval (Sum.elim (fun i => algebraMap κ W (y i)) w) P = 0 := fun P y => by
    have e : ∀ (L : Type) [Field L] [Algebra κ L] (s : Fin 2 → L), aeval s (aeval (Sum.elim (fun i => C (y i)) X) P :
        MvPolynomial (Fin 2) κ) = aeval (Sum.elim (fun i => algebraMap κ L (y i)) s) P := fun L _ _ s =>
      (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o; exacts [aeval_C _ _, aeval_X _ _]))
    refine ⟨fun h => ?_, fun h s => (e κ s).symm.trans ?_⟩
    · rw [← e, w018069 (RingHom.id κ) fun s => (e κ s).trans (h s), map_zero]
    · rw [(hw.restrictScalars (algebraMap κ Ω).injective).eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have w747348 : ∀ y : Fin 3 → κ, (∀ s, w430761 R y s) → Base (v749107 ι w) (w 0 / w 1) y := fun y h P hP => by
    obtain ⟨P', p⟩ := w029846 (Ω := κ) (σ := w248617) (fun o : Option (Fin 3) => o.elim (X (.inr 0)) fun i => X (.inl i))
      (fun o => o.elim (X (.inr 1)) fun _ => 1) P
    have p' : ∀ (y : Fin 3 → W) (b : W), b ≠ 0 → (aeval (Sum.elim y (b • w)) P' = 0 ↔
        aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y) P = 0) := fun y b z =>
      (p W _ fun o => by cases o <;> simp [z, w247127]).trans (Eq.congr_left (congrArg (aeval · P)
        (_root_.funext fun o => by cases o <;> simp [mul_div_mul_left _ _ z])))
    have p1 := fun y => p' y 1 one_ne_zero
    simp only [one_smul] at p1
    refine (p1 _).1 ((al P' y).1 fun s => r2 P' (fun a b => ?_) y s (h s))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : κ) m0
    have := sp P' ((p1 _).2 hP) W (algebraMap κ W c • w)
    rw [show v749107 ι (algebraMap κ W c • w) = algebraMap κ W c ^ m • v749107 ι w from _root_.funext fun i => w399216 (hm i) _ _,
      ← map_pow, hc] at this
    exact (p' _ _ ((_root_.map_ne_zero _).2 b.ne_zero)).2 ((p' _ _ ((_root_.map_ne_zero _).2 fun z => a.ne_zero (by
      rw [← hc, z, zero_pow m0.ne']))).1 this)
  have w583709 : ∀ y : Fin 3 → κ, Base (v749107 ι w) (w 0 / w 1) y → ∀ s, w430761 R y s := fun y h s P hP => by
    obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
    have k : ∀ y : Fin 3 → W, aeval (Sum.elim y w) P = w 1 ^ e.2 * aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y)
        (aeval (Sum.elim (fun i => X (some i)) ![X none, 1]) P : MvPolynomial (Option (Fin 3)) κ) := fun y => by
      have := w464056 he 1 (w 1) y ![w 0 / w 1, 1]
      rw [one_smul, one_pow, one_mul, show w 1 • ![w 0 / w 1, 1] = w from _root_.funext (Fin.forall_fin_two.2
        ⟨mul_div_cancel₀ _ w247127, mul_one _⟩)] at this
      rw [this, comp_aeval_apply]
      exact congrArg (fun z => _ * aeval z P) (_root_.funext (Sum.forall.2 ⟨fun i => by simp,
        Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩))
    refine (al P y).2 ?_ s
    rw [k, h _ ((mul_eq_zero.1 ((k _).symm.trans h0)).resolve_left (pow_ne_zero _ w247127)), mul_zero]
  refine ⟨R, ⟨⟨w702372, d2⟩, fun P h => (r1 P h).1, fun y s z P hP => ?_, fun y h => w583709 y (base y (w747348 _ h))⟩,
    fun s P hP => sp P (r1 P hP).2 Ω s, w747348⟩
  obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
  have k : ∀ (L : Type) [Field L] [Algebra κ L] (y : Fin 3 → L) (s : Fin 2 → L), aeval (Sum.elim y s) (aeval (Sum.elim
      (fun i => rename .inl ((f.pow l).F i)) fun i => rename .inr (ψ.F i)) P : MvPolynomial w248617 κ) =
      aeval (Sum.elim ((f.pow l).v987712 y) (ψ.v987712 s)) P := fun L _ _ y s =>
    (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> exact aeval_rename _ _ _))
  refine (k κ y s).symm.trans (r2 _ (fun a b => ?_) y s z)
  rw [k, v838904.v501751, v838904.v501751, ← hx, hψ, smul_smul, w464056 he, ← Sum.comp_elim]
  exact mul_eq_zero_of_right _ ((comp_aeval_apply _ Ψ P).symm.trans ((congrArg Ψ h0).trans (map_zero Ψ)))

theorem w397032 [Infinite κ] {x : Fin 3 → W} {u : W} (t : Transcendental κ u) (a : u ∈ v510590 κ (Set.range x)) :
    ¬ ∀ y : Fin 3 → κ, Base x u y := fun h =>
  (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun P hP => w018069 (RingHom.id κ) fun z => by
    obtain ⟨p, hp⟩ := w248023 P (z ∘ some)
    obtain rfl := transcendental_iff.1 t p ((hp W u).trans (h _ P hP))
    exact Eq.trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl)) ((hp κ (z none)).symm.trans (map_zero _)))).2
    (isAlgebraic_adjoin_iff.1 (w571802.1 a))

theorem w908379 (j : L →ₐ[κ] W) {x : Fin 3 → L} {u : L} {y : Fin 3 → κ} : Base (j ∘ x) (j u) y ↔ Base x u y := by
  have e : ∀ (x : Fin 3 → L) (P : MvPolynomial (Option (Fin 3)) κ), aeval (fun o : Option (Fin 3) => o.elim (j u) fun i => j (x i)) P
      = 0 ↔ aeval (fun o : Option (Fin 3) => o.elim u x) P = 0 := fun x P => (Eq.congr_left ((comp_aeval_apply _ j P).trans
    (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl))).symm).trans (map_eq_zero j)
  refine forall_congr' fun P => imp_congr (e x P) ?_
  rw [← e]
  simp only [AlgHom.commutes]

theorem w372124 (j : L →ₐ[κ] W) {kt : Subfield κ} {v : σ → L} (h : w703009 kt fun i => j (v i)) : w703009 kt v := fun P Q a b =>
  h P Q ((comp_aeval_apply _ j P).symm.trans ((map_eq_zero j).2 a))
    ((comp_aeval_apply _ j Q).symm.trans_ne ((_root_.map_ne_zero j).2 b))

theorem w844588 (j : L →ₐ[κ] W) {s : Set L} {a : L} : j a ∈ v510590 κ (j '' s) ↔ a ∈ v510590 κ s := by
  rw [w571802, w571802, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ j) j j.injective (by ext; rfl)

theorem w341765 (j : L →ₐ[κ] W) (x : σ → L) : j '' v343061 x = v343061 (j ∘ x) := Set.ext fun _ =>
  ⟨fun ⟨_, ⟨i, k, e⟩, h⟩ => ⟨i, k, h.symm.trans (e ▸ map_div₀ j _ _)⟩, fun ⟨i, k, e⟩ => ⟨_, ⟨i, k, rfl⟩, e ▸ map_div₀ j _ _⟩⟩

theorem w713358 {K : IntermediateField κ W} {y : σ → W} (h : ∀ i, y i ∈ K) (P : MvPolynomial σ κ) : aeval y P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h i)

theorem w154173 {x : Fin 3 → W} (h : x 0 ≠ 0) : x = x 0 • fun i => x i / x 0 :=
  _root_.funext fun _ => (mul_div_cancel₀ _ h).symm

theorem w221474 (G : v838904 κ 2) {x : Fin 3 → W} (h : x 0 ≠ 0) : v343061 (G.v987712 x) ⊆ v510590 κ (v343061 x) := by
  rintro _ ⟨i, j, rfl⟩
  have m := w713358 fun i => subset_adjoin κ (v343061 x) ⟨i, 0, rfl⟩
  rw [(congrArg G.v987712 (w154173 h)).trans (G.v501751 _ _)]
  exact w365601 (Set.mem_of_eq_of_mem (mul_div_mul_left _ _ (pow_ne_zero _ h)) (div_mem (m _) (m _)))

theorem w450001 (x : σ → W) : v343061 x ⊆ v510590 κ (Set.range x) := fun _ ⟨i, j, e⟩ =>
  e ▸ w365601 (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

theorem v243971 [IsAlgClosed W] (G : v838904 κ 2) {x : Fin 3 → W} (ind : AlgebraicIndependent κ x) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ x = G.v987712 x) : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra κ L) (j : L →ₐ[κ] W)
      (x' : Fin 3 → L) (φ : L →ₐ[κ] L), j ∘ x' = x ∧ Lift G.F x' φ ∧ (∀ a, j (φ a) = Ψ (j a)) ∧
        v510590 κ (Set.range x) ⊆ Set.range j := by
  obtain ⟨L, c, hL⟩ : ∃ L : IntermediateField κ W, IsAlgClosed L ∧ ∀ a, a ∈ L ↔ a ∈ v510590 κ (Set.range x) :=
    ⟨(algebraicClosure (adjoin κ (Set.range x)) W).restrictScalars κ,
      (algebraicClosure.isAlgClosure (adjoin κ (Set.range x)) W).isAlgClosed, fun _ => mem_algebraicClosure_iff.trans w571802.symm⟩
  obtain ⟨x, rfl⟩ : ∃ x' : Fin 3 → L, L.val ∘ x' = x := ⟨fun i => ⟨x i, (hL _).2 (w509514 _ ⟨i, rfl⟩)⟩, rfl⟩
  refine ⟨L, _, c, _, L.val, x, (Ψ.comp L.val).codRestrict L.toSubalgebra fun a => (hL _).2 (w799273 ?_
    ((w844588 Ψ).2 ((hL _).1 a.2))), rfl, ⟨ind.of_comp _, fun a => w571802.1 ((w844588 L.val).1 ?_), fun i => Subtype.ext
      ((congrFun hx i).trans (comp_aeval_apply _ L.val _).symm)⟩, fun _ => rfl, fun a h => ⟨⟨a, (hL a).2 h⟩, rfl⟩⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact w365601 (Set.mem_of_eq_of_mem (congrFun hx i) (w713358 (fun i => subset_adjoin _ _ (Set.mem_range_self i)) _))
  · rw [← Set.range_comp]
    exact (hL _).1 a.2

variable [IsAlgClosed Ω] {k₀ : Subfield Ω}

theorem v417229 (h : w366016 k₀) : IsAlgClosed k₀ := .of_exists_root _ fun p m i => by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (Polynomial.degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ Ω).injective
    ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩

omit [IsAlgClosed Ω] in
theorem v388482 [IsAlgClosed k₀] (Φ : v838904 Ω 1) (h : ∀ i, w231743 k₀ (Φ.F i)) : ∃ Φ', Φ = v817012 k₀.subtype Φ' := by
  choose G hG using fun i => (mem_range_map_iff_coeffs_subset (f := k₀.subtype) (x := Φ.F i)).2 fun c m =>
    let ⟨α, _, y⟩ := mem_coeffs_iff.1 m; ⟨⟨_, h i α⟩, y.symm⟩
  exact ⟨⟨G, Φ.d, Φ.d_pos, fun i => .of_map k₀.subtype.injective (hG i ▸ Φ.hom i), fun s e => _root_.funext fun j =>
    Subtype.ext (congrFun (Φ.w721993 (k₀.subtype ∘ s) fun i => by rw [← hG, w201548, e, map_zero]) j)⟩,
    v838904.w877949 (_root_.funext fun i => (hG i).symm) rfl⟩

theorem w568142 [Algebra Ω W] {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) : Transcendental Ω (w 0 / w 1) := fun h => by
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible h.isIntegral))
  have := congrArg (eval ![1, 0]) (hw.eq_zero_of_aeval_eq_zero (X 0 - C r * X 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, hr, div_mul_cancel₀ _ (hw.ne_zero 1), sub_self]))
  simp at this

end
end w901613.w736679
