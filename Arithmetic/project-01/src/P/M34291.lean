import P.M00384
set_option autoImplicit false

noncomputable section
namespace w810138.w954241
open Matrix Complex Filter Topology Metric w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev v463679 (j : Bool) : w768082 g → w768082 (g + g) := Sum.map (v602423 j) (v602423 j)
theorem w681151 (j : Bool) (a : Fin g) : finSumFinEquiv.symm (v602423 j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem w264050 (j : Bool) (p : w768082 g) : e2 g (v463679 j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, w681151]
theorem w613597 {i j : Bool} {a b : Fin g} : v602423 i a = v602423 j b ↔ i = j ∧ a = b := by
  rw [v602423, v602423, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem w265540 (x : w768082 (g + g)) : ∃ j p, x = v463679 j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (w264050 false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (w264050 true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem w255899 (a : Bool → v460876 g R) (i j : Bool) (p q : w768082 g) : w322391 a (v463679 i p) (v463679 j q) = if i = j then a j p q else 0 := by
  rw [w322391, submatrix_apply, w264050, w264050]; cases i <;> cases j <;> simp
theorem w069988 {A B : v460876 (g + g) R} (h : ∀ i j p q, A (v463679 i p) (v463679 j q) = B (v463679 i p) (v463679 j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := w265540 x
  obtain ⟨j, q, rfl⟩ := w265540 y
  exact h i j p q
def w274934 (g : ℕ) (R : Type) [CommRing R] : (Bool → v460876 g R) →ₐ[R] v460876 (g + g) R := .ofLinearMap
  { toFun := w322391
    map_add' := fun a b => w069988 fun i j p q => by simp only [Matrix.add_apply, w255899]; split_ifs <;> simp
    map_smul' := fun c a => w069988 fun i j p q => by simp only [Matrix.smul_apply, w255899]; split_ifs <;> simp }
  (by simp [w322391]) fun a b => by simp [w322391, fromBlocks_multiply]
theorem w080621 (a : Bool → v460876 g R) : (w322391 a)ᵀ = w322391 fun j => (a j)ᵀ := by simp [w322391, fromBlocks_transpose]
theorem w323186 : w322391 (fun _ => J (Fin g) R) = J (Fin (g + g)) R := w069988 fun i j p q => by
  rw [w255899]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, w613597, h]
theorem w295970 {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → v460876 g R) :
    (w322391 a).map f = w322391 fun j => (a j).map f := w069988 fun i j p q => by
  simp only [Matrix.map_apply, w255899]; split_ifs <;> simp [h]
theorem w339601 (a b : Bool → v460876 g R) : w322391 a * w322391 b = w322391 fun j => a j * b j := ((w274934 g R).map_mul a b).symm
end
def w443170 (g : ℕ) : (Bool → w467740 g) →* w467740 (g + g) where
  toFun γ := ⟨w322391 fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← w323186, w080621, w339601, w339601]; exact congrArg w322391 (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (w274934 g ℤ).map_one
  map_mul' γ δ := Subtype.ext (w339601 (fun j => (γ j).1) fun j => (δ j).1).symm

theorem w131020 : w864931 := fun g => ⟨fun R _ => ⟨w274934 g R, fun _ => rfl, w080621, w323186, w255899⟩, w265540, w443170 g, fun _ => rfl⟩

def w574846 (g : ℕ) : w541248 g →ₗ[ℂ] w300491 g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem w809892 {τ : w300491 g} (h : τ.IsSymm) : sym (w074208 τ) = τ := by
  ext i j; simp only [sym, of_apply, w074208]; split_ifs; exacts [rfl, h.apply i j]
theorem w610094 {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem w753247 : w940536 := by
  intro l1 w367541 w030712 _ g
  have w419095 := fun {g} v => ((w367541 g).2.1 v).2
  have sd : ∀ v : Bool → w541248 g, sym (w325479 v) = _ := fun v => w809892 (((w419095 _).fromBlocks (by simp) (w419095 _)).submatrix _)
  have hs : ∀ v : Bool → w541248 g, (∀ j, v j ∈ w624951 g) → w325479 v ∈ w624951 (g + g) := fun v h => ⟨w419095 _, by
    have := (w610094 (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have w083718 : ∀ v : Bool → w541248 g, (∀ j, v j ∈ w624951 g) → w990159 (w325479 v) = w322391 fun j => w990159 (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (w990159 (v j))).2 rfl
    unfold w408147 at c
    have e : fromRows (sym (w325479 v)) (1 : w300491 (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : w300491 g)) 0 0
        (fromRows (sym (v true)) (1 : w300491 g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := w265540 x
      rw [submatrix_apply, w264050, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        w681151] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [w408147, e, w295970 _ ofReal_zero, w322391, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := w701003 j
        map_add' := fun v w => congrArg (fun τ : w300491 (g + g) => w074208 (τ.submatrix (v602423 j) (v602423 j))) ((w574846 _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : w300491 (g + g) => w074208 (τ.submatrix (v602423 j) (v602423 j))) ((w574846 _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := w325479
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨w419095 _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, w083718 v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : w541248 g, sym (a + b) = sym a + sym b := (w574846 g).map_add
    simp only [w325479, w074208, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : w541248 g, sym (v • b) = v • sym b := (w574846 g).map_smul v
    simp only [w325479, w074208, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [w701003, w809892 ((w419095 v).submatrix _)]
    exact h.2.submatrix fun a b e => (w613597.1 e).2
  · rw [w701003, sd, ← ((w367541 g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [w681151]
  · obtain rfl : γ = w443170 g δ := Subtype.ext e
    have a := fun j => ((w367541 g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, w154094 ℝ (w443170 g δ) = w322391 fun j => w154094 ℝ (δ j) := fun δ => w295970 Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((w367541 _).2.1 (w177209 _ _)).1, (l1 _).2.1 ((w367541 _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((w367541 _).2.1 _).1]
    refine (((w030712 _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (w083718 _ a).symm)
    rw [w919917, ← map_inv, s, s, w083718 v h, w339601, w339601]
    exact congrArg w322391 (funext fun j => (((w030712 _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → w541248 g, (∀ j, v j ∈ w624951 g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ w814766 (sym (w325479 v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ w814766 (sym (v false)) *ᵥ x + y ⬝ᵥ w814766 (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show w814766 (sym (w325479 v)) = w322391 fun j => w814766 (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) w323186.symm (w083718 v h)).trans
        ((congrArg _ (w339601 _ _)).trans (map_neg (w274934 g ℝ) fun j => J (Fin g) ℝ * w990159 (v j)).symm), w322391, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem w574075 : w991711 := by
  intro w367541 _ w271599 g d e _ _ h S Γ H U
  obtain ⟨w747348, ⟨ι, hι⟩, -, b⟩ := w271599 g
  choose π hπ using w747348
  have inj : Function.Injective (w443170 g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [w443170, w255899] using congrArg (fun a : w467740 (g + g) => a.1 (v463679 j p) (v463679 j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (w443170 g) inj
  have w573381 : ∀ {p : w052118 (g + g) d e} {v : Bool → w541248 g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ w624951 g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((w367541 _).2.2.2 γ _ (a ▸ ((b v).2 (w573381 c)).1)).1⟩,
      ?_, fun w579066 h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (w573381 c')).2.2.1 _ δ rfl), fun j => (H j).1.w050415 _ (a j trivial) _ (c' j)⟩
  · choose r w575353 B w971503 w643057 w101995 using fun j => (H j).1.loc w579066 h0
    have w130284 : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) w579066 := fun j σ a =>
      ((w643057 j σ a).1 w579066 (mem_ball_self (w575353 j))).continuousAt.snd
    have w283160 : ∀ᶠ w in 𝓝 w579066, ∀ j, w ∈ ball w579066 (r j) := eventually_all.2 fun j => ball_mem_nhds _ (w575353 j)
    have fin := Set.Finite.pi' w971503
    have ev : ∀ᶠ w in 𝓝 w579066, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j w579066).2 = (σ false w579066).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j w579066).2 = (σ false w579066).2
        · obtain ⟨W, w247127, w187560⟩ := U (w579066, (σ false w579066).2) h0
          filter_upwards [w283160, (continuousAt_id.prodMk (w130284 _ _ (a false))).preimage_mem_nhds w247127,
            (continuousAt_id.prodMk (w130284 _ _ (a j))).preimage_mem_nhds (c ▸ w247127)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (w187560 ⟨z, j, _, (w643057 j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (w643057 _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((w130284 _ _ (a j)).ne_iff_eventually_ne (w130284 _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (w283160.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j w579066).2 = (σ false w579066).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have w464246 := fun j w x => (w643057 j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (w464246 j w x))).prod
        (analyticAt_snd.comp (w464246 false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (w643057 j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => w101995 j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨w443170 g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg w325479 (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (w177209 _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((w643057 j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W w247127 w187560 using fun j => (H j).1.inj _ (c j)
    have w165243 : ∀ {p : w052118 (g + g) d e} {v}, p.2.1 = w325479 v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : w052118 (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [w165243 a]; exact w247127 j), ?_⟩
    rintro q ⟨⟨x, x1, w838305⟩, w862646⟩ q' ⟨⟨y, w223984, y2⟩, w501625⟩ e
    have u := fun j => w187560 j ⟨w838305 j, w165243 x1 j ▸ w862646 j⟩ ⟨y2 j, w165243 w223984 j ▸ w501625 j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg w325479 (funext fun j => congrArg (·.2.1) (u j))).trans w223984.symm))
      (congrArg (·.2.2) (u false)))

end w810138.w954241
