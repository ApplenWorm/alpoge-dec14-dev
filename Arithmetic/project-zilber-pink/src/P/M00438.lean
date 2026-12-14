import P.M63912
import P.M62804
import P.M09712

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.W
open LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {F L M : Type} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [AddCommGroup M]
  [Module F M] [FiniteDimensional F M]

theorem w323419 [IsKilling F L] : derivedSeries F L 1 = ⊤ := by
  have : (derivedSeries F L 1)ᶜ = ⊥ := (hasTrivialRadical_iff_no_abelian_ideals F L).1 inferInstance _ ⟨fun x y =>
    Subtype.ext ((inf_compl_eq_bot (a := derivedSeries F L 1)).le
      ⟨LieSubmodule.lie_mem_lie trivial trivial, LieSubmodule.lie_mem _ y.2⟩)⟩
  exact compl_eq_bot.1 this

section
variable [LieRingModule L M] [LieModule F L M]
theorem triv [IsKilling F L] (h : traceForm F L M = 0) (x : L) (m : M) : ⁅x, m⁆ = 0 := by
  have := isNilpotent_derivedSeries_of_traceForm_eq_zero h
  have : LieRing.IsNilpotent (toEnd F L M).range := (LieAlgebra.isNilpotent_iff_forall (R := F)).2 fun ⟨_, y, e⟩ =>
    LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _ (LieAlgebra.ad_nilpotent_of_nilpotent
      (e ▸ isNilpotent_toEnd_of_isNilpotent F (derivedSeries F L 1) M ⟨y, w323419.ge trivial⟩))
  obtain ⟨k, e⟩ := (isSolvable_iff F (toEnd F L M).range).1 inferInstance
  rw [← LieIdeal.derivedSeries_map_eq k (toEnd F L M).surjective_rangeRestrict, LieIdeal.derivedSeries_eq_top k w323419] at e
  exact LinearMap.congr_fun (Subtype.ext_iff.1 (e.le (LieIdeal.mem_map (x := x) trivial))) m

theorem w780968 [IsKilling F L] (h : traceForm F L M ≠ 0) : ∃ Ω : End F M, ¬IsNilpotent Ω ∧ (∀ y, Commute Ω (toEnd F L M y)) ∧
    ∀ v, Ω v ∈ Submodule.span F {v | ∃ (x : L) (w : M), ⁅x, w⁆ = v} := by
  let R : LieIdeal F L := ⟨LinearMap.ker (traceForm F L M), fun {y x} a => LinearMap.ext fun w =>
    (traceForm_apply_lie_apply' ..).trans (neg_eq_zero.2 (LinearMap.congr_fun (LinearMap.mem_ker.1 a) _))⟩
  obtain ⟨I, c⟩ := exists_isCompl R
  let B : LinearMap.BilinForm F I := (traceForm F L M).restrict I.toSubmodule
  have hB : ∀ x y, B x y = traceForm F L M x y := fun _ _ => rfl
  have nd : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x a => Subtype.ext (c.inf_eq_bot.le ⟨LinearMap.ext fun w => by
    obtain ⟨r, p, y, q, rfl⟩ := (LieSubmodule.mem_sup _ _ w).1 (c.sup_eq_top.ge trivial)
    rw [map_add, traceForm_comm, LinearMap.mem_ker.1 p]
    exact (zero_add _).trans (a ⟨y, q⟩), x.2⟩)
  have w419095 : B.IsSymm := ⟨fun _ _ => traceForm_comm ..⟩
  have n : B.Nondegenerate := ⟨nd, fun x a => nd x fun y => (w419095.1 _ _).trans (a y)⟩
  let b := finBasis F I
  let b' := B.dualBasis n b
  have e1 : ∀ x, x = ∑ j, B x (b j) • b' j := fun x => by simpa [b'] using (b'.sum_repr x).symm
  have e2 : ∀ x, x = ∑ j, B (b' j) x • b j := fun x => by
    refine (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp [b', LinearMap.BilinForm.apply_dualBasis_left]
  replace e1 : ∀ (y : L) j, ⁅y, (b' j).1⁆ = ∑ i, traceForm F L M ⁅y, (b' j).1⁆ (b i) • (b' i).1 := fun y j => by
    simpa [hB] using congrArg I.incl (e1 ⁅y, b' j⁆)
  replace e2 : ∀ (y : L) j, ⁅y, (b j).1⁆ = ∑ i, traceForm F L M (b' i) ⁅y, (b j).1⁆ • (b i).1 := fun y j => by
    simpa [hB] using congrArg I.incl (e2 ⁅y, b j⁆)
  let Ω := ∑ j, toEnd F L M (b j) ∘ₗ toEnd F L M (b' j)
  have o : ∀ v, Ω v = ∑ j, ⁅(b j).1, ⁅(b' j).1, v⁆⁆ := fun v => by simp [Ω]
  refine ⟨Ω, fun t => h (LinearMap.ker_eq_top.1 (congrArg LieSubmodule.toSubmodule (eq_top_of_isCompl_bot (x := R) ?_))),
    fun y => LinearMap.ext fun v => ?_, fun v => o v ▸ sum_mem fun j _ => Submodule.subset_span ⟨_, _, rfl⟩⟩
  · replace t := (LinearMap.isNilpotent_trace_of_isNilpotent t).eq_zero
    simp only [Ω, map_sum, ← traceForm_apply_apply, ← hB, b', LinearMap.BilinForm.apply_dualBasis_right n w419095] at t
    have : finrank F I = 0 := by simpa using t
    rwa [(LieSubmodule.toSubmodule_eq_bot I).1 ((Submodule.finrank_eq_zero (S := I.toSubmodule)).1 this)] at c
  have : ∑ j, ⁅⁅y, (b j).1⁆, ⁅(b' j).1, v⁆⁆ + ∑ j, ⁅(b j).1, ⁅⁅y, (b' j).1⁆, v⁆⁆ = 0 := by
    conv_lhs => enter [1, 2, j]; rw [e2]
    conv_lhs => enter [2, 2, j]; rw [e1]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, traceForm_apply_lie_apply', neg_smul, Finset.sum_neg_distrib,
      neg_lie, lie_neg]
    rw [Finset.sum_comm, add_neg_cancel]
  rw [End.mul_apply, End.mul_apply, o, o, toEnd_apply_apply, toEnd_apply_apply, lie_sum]
  simp only [leibniz_lie y, lie_add, Finset.sum_add_distrib]
  rw [← add_assoc, this, zero_add]

theorem w104601 [IsKilling F L] (m : M) :
    ∃ z : M, (∀ x : L, ⁅x, z⁆ = 0) ∧ m - z ∈ Submodule.span F {v | ∃ (x : L) (w : M), ⁅x, w⁆ = v} := by
  induction hd : finrank F M using Nat.strong_induction_on generalizing M with | _ d ih =>
  by_cases h : traceForm F L M = 0
  · exact ⟨m, (triv h · m), sub_self m ▸ zero_mem _⟩
  obtain ⟨Ω, n, cm, o⟩ := w780968 h
  obtain ⟨k, w456038, w475049⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow Ω).and (Filter.eventually_ge_atTop 1)).exists
  let K : LieSubmodule F L M := ⟨LinearMap.ker (Ω ^ k), fun {y v} a =>
    (LinearMap.congr_fun ((cm y).pow_left k).eq v).trans (by rw [End.mul_apply, LinearMap.mem_ker.1 a, map_zero])⟩
  obtain ⟨u, u1, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (w456038.sup_eq_top.ge (Submodule.mem_top (x := m)))
  obtain ⟨z, w617143, w020316⟩ := ih _ (hd ▸ Submodule.finrank_lt fun e => n ⟨k, LinearMap.ker_eq_top.1 e⟩) (M := K) ⟨u, u1⟩ rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le w475049
  refine ⟨z, fun x => congrArg Subtype.val (w617143 x), add_sub_right_comm u _ _ ▸ add_mem ((Submodule.span_le
    (p := (Submodule.span F {v | ∃ (x : L) (w : M), ⁅x, w⁆ = v}).comap K.toSubmodule.subtype)).2
      (by rintro _ ⟨x, w, rfl⟩; exact Submodule.subset_span ⟨x, w, rfl⟩) w020316) ?_⟩
  rw [pow_add, pow_one]
  exact o _
end

theorem w011594 [IsKilling F L] (ρ : L →ₗ⁅F⁆ End F M) {P Q : Submodule F M} (l : Q ≤ P) (h : ∀ x, ∀ w ∈ P, ρ x w ∈ Q) {m : M}
    (a : m ∈ P) : ∃ z, (∀ x, ρ x z = 0) ∧ m - z ∈ Q := by
  let _ := LieRingModule.compLieHom M ρ
  have := LieModule.compLieHom M ρ
  let K : LieSubmodule F L M := ⟨P, fun {y v} a => l (h y v a)⟩
  obtain ⟨z, w617143, w020316⟩ := w104601 (F := F) (L := L) (M := K) ⟨m, a⟩
  exact ⟨z, fun x => congrArg Subtype.val (w617143 x), (Submodule.span_le (p := Q.comap P.subtype)).2
    (by rintro _ ⟨x, w, rfl⟩; exact h x w.1 w.2) w020316⟩

theorem w345583 : w006683 := fun F _ _ L _ _ _ _ V _ _ _ _ _ => ⟨fun N => by
  obtain ⟨g, c⟩ := N.toSubmodule.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨p, p1, p2⟩ : ∃ p : End F V, LinearMap.IsProj N.toSubmodule p :=
    ⟨N.toSubmodule.subtype ∘ₗ g, fun v => (g v).2, fun v m => congrArg Subtype.val (LinearMap.congr_fun c ⟨v, m⟩)⟩
  let Q : Submodule F (End F V) := ⟨⟨⟨{f | (∀ v, f v ∈ N) ∧ ∀ v ∈ N, f v = 0}, fun a b => ⟨fun v => add_mem (a.1 v) (b.1 v),
    fun v m => by simp [a.2 v m, b.2 v m]⟩⟩, fun _ => zero_mem _, fun _ _ => rfl⟩, fun c _ a =>
      ⟨fun v => N.smul_mem c (a.1 v), fun v m => by simp [a.2 v m]⟩⟩
  obtain ⟨z, w617143, w020316, w209388⟩ := w011594 ((LieAlgebra.ad F _).comp (toEnd F L V)) (le_sup_right (a := F ∙ p) (b := Q)) (fun x => show _ ≤ Q.comap _ from
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨fun v => sub_mem (N.lie_mem (p1 v)) (p1 _), fun v m =>
      sub_eq_zero.2 ((congrArg (⁅x, ·⁆) (p2 v m)).trans (p2 _ (N.lie_mem m)).symm)⟩) fun f a => ⟨fun v => sub_mem
        (N.lie_mem (a.1 v)) (a.1 _), fun v m => sub_eq_zero.2 (((congrArg (⁅x, ·⁆) (a.2 v m)).trans (lie_zero x)).trans
          (a.2 _ (N.lie_mem m)).symm)⟩) (Submodule.mem_sup_left (Submodule.mem_span_singleton_self p))
  exact ⟨⟨LinearMap.ker z, fun {x v} a => (sub_eq_zero.1 (LinearMap.congr_fun (w617143 x) v)).symm.trans
    ((congrArg (⁅x, ·⁆) (LinearMap.mem_ker.1 a)).trans (lie_zero x))⟩, LieSubmodule.isCompl_toSubmodule.1
      (LinearMap.IsProj.isCompl ⟨fun v => by simpa using sub_mem (p1 v) (w020316 v), fun v m =>
        (sub_eq_zero.1 (w209388 v m)).symm.trans (p2 v m)⟩)⟩⟩

section
variable [IsAlgClosed F] [LieRingModule L M] [LieModule F L M]
omit [FiniteDimensional F L] in
theorem w179504 {n : L} (h : n ∈ lowerCentralSeries F L L 1) (c : ∀ y : L, ⁅n, ⁅n, y⁆⁆ = 0) : IsNilpotent (toEnd F L M n) := by
  have z : ∀ χ, (toEnd F L M n).maxGenEigenspace χ ≤ (toEnd F L M n).maxGenEigenspace 0 := fun χ => by
    rcases eq_or_ne χ 0 with rfl | d
    · rfl
    let G : LieSubmodule F L M := ⟨(toEnd F L M n).maxGenEigenspace χ, fun {y m} k => by
      simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := (0 : F)) (y := y)
        ((End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simp [pow_two, c]⟩) k⟩
    have q : LinearMap.trace F G (toEnd F L G n - χ • 1) = 0 := (LinearMap.isNilpotent_trace_of_isNilpotent (End.isNilpotent_iff_of_finite.2
      fun m => ((End.mem_maxGenEigenspace _ _ _).1 m.2).imp fun k a => Subtype.ext (Eq.trans (by
        clear a
        induction k with
        | zero => rfl
        | succ k i => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← i]; rfl) a))).eq_zero
    rw [map_sub, trace_toEnd_eq_zero_of_mem_lcs F L G le_rfl h, map_smul, LinearMap.trace_one] at q
    have : finrank F G = 0 := by simpa [d] using q
    exact ((Submodule.finrank_eq_zero (S := G.toSubmodule)).1 this).le.trans bot_le
  refine End.isNilpotent_iff_of_finite.2 fun m => ?_
  simpa using (End.mem_maxGenEigenspace _ _ _).1
    (iSup_le z ((End.iSup_maxGenEigenspace_eq_top _).ge (Submodule.mem_top (x := m))))

omit [FiniteDimensional F L] in
theorem abel (nd : ∀ x, (∀ y, traceForm F L M x y = 0) → x = 0) (I : LieIdeal F L) (a : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0)
    (d : I ≤ lowerCentralSeries F L L 1) : I = ⊥ := by
  have : LieModule.IsNilpotent I M := (LieModule.isNilpotent_iff_forall' (R := F)).2 fun x =>
    w179504 (M := M) (n := x.1) (d x.2) fun y => a _ x.2 _ (lie_mem_left F L I _ _ x.2)
  obtain ⟨k, e⟩ := LieModule.IsNilpotent.nilpotent F I M
  refine eq_bot_iff.2 fun x m => nd x fun y =>
    (LinearMap.isNilpotent_trace_of_isNilpotent ⟨k, LinearMap.ext fun v => ?_⟩).eq_zero
  have : ∀ j, ((toEnd F L M x ∘ₗ toEnd F L M y) ^ j) v ∈ I.lcs M j := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ', LieIdeal.lcs_succ]; exact LieSubmodule.lie_mem_lie m (LieSubmodule.lie_mem _ i)
  have := this k
  rwa [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, e] at this

theorem w562401 (nd : ∀ x, (∀ y, traceForm F L M x y = 0) → x = 0) (z : ∀ x : L, (∀ y : L, ⁅y, x⁆ = 0) → x = 0) :
    IsKilling F L :=
  have : HasTrivialRadical F L := (hasTrivialRadical_iff_no_abelian_ideals F L).2 fun I _ => eq_bot_iff.2 fun x k =>
    z x fun y => (abel nd (I ⊓ _) (fun x a y b => congrArg Subtype.val (trivial_lie_zero I I ⟨x, a.1⟩ ⟨y, b.1⟩))
      inf_le_right).le (show ⁅y, x⁆ ∈ _ from ⟨I.lie_mem k, LieSubmodule.lie_mem_lie trivial trivial⟩)
  inferInstance
end

theorem w551601 [IsAlgClosed F] {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : L →ₗ⁅F⁆ Matrix ι ι F)
    (nd : ∀ x, (∀ y, (ρ x * ρ y).trace = 0) → x = 0) (z : ∀ x : L, (∀ y : L, ⁅y, x⁆ = 0) → x = 0) : IsKilling F L := by
  let φ := (Matrix.toLinAlgEquiv' (R := F) (n := ι)).toAlgHom.toLieHom.comp ρ
  let _ := LieRingModule.compLieHom (ι → F) φ
  have := LieModule.compLieHom (ι → F) φ
  exact w562401 (M := ι → F) (fun x a => nd x fun y =>
    ((Matrix.trace_toLin'_eq _).symm.trans (congrArg _ (Matrix.toLin'_mul _ _))).trans (a y)) z

theorem w297028 : IsKilling F L ↔ ∀ x : L, (∀ y : L, ⁅x, ⁅x, y⁆⁆ = 0) → x = 0 := by
  refine ⟨fun _ x a => (IsKilling.killingForm_nondegenerate F L).1 x fun y =>
    (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, LinearMap.ext fun z => ?_⟩).eq_zero, fun h => ?_⟩
  · have := a ⁅y, ⁅y, z⁆⁆
    rw [leibniz_lie x y, lie_add, leibniz_lie x ⁅x, y⁆, a, zero_lie, zero_add, lie_lie, a, lie_zero, sub_zero,
      ← two_smul F, smul_eq_zero_iff_right two_ne_zero] at this
    exact this
  · have : HasTrivialRadical F L := (hasTrivialRadical_iff_no_abelian_ideals F L).2 fun I _ => eq_bot_iff.2 fun x k =>
      h x fun y => congrArg Subtype.val (trivial_lie_zero I I ⟨x, k⟩ ⟨_, lie_mem_left F L I _ _ k⟩)
    infer_instance

theorem w931361 : w525142 := fun F _ _ L _ _ _ _ m ρ => by
  refine ⟨fun x h => w581521.L.w300158 _ ρ.range.toSubmodule (by rintro _ ⟨y, rfl⟩; exact ⟨_, ρ.map_lie x y⟩) fun y a =>
    (Submodule.span_le (p := LinearMap.ker (Matrix.traceLinearMap _ F F ∘ₗ LinearMap.mulRight F y ∘ₗ ρ.toLinearMap))).2
      ?_ h, fun nd => ?_⟩
  · rintro _ ⟨b, r, t, rfl⟩
    obtain ⟨c, e⟩ := a _ ⟨b, rfl⟩
    exact (congrArg (fun A => (A * y).trace) (ρ.map_lie b r)).trans ((w230523.N.w906897 _ _ _).trans
      ((congrArg (fun A => (A * ρ r).trace) e.symm).trans ((Matrix.trace_mul_comm _ _).trans (t c))))
  let φ := (Matrix.toLinAlgEquiv' (R := F) (n := Fin m)).toAlgHom.toLieHom.comp ρ
  let _ := LieRingModule.compLieHom (Fin m → F) φ
  have := LieModule.compLieHom (Fin m → F) φ
  replace nd : ∀ x, (∀ y, traceForm F L (Fin m → F) x y = 0) → x = 0 := fun x a => nd x fun y =>
    ((Matrix.trace_toLin'_eq _).symm.trans (congrArg _ (Matrix.toLin'_mul _ _))).trans (a y)
  have n : (traceForm F L (Fin m → F)).Nondegenerate := ⟨nd, fun x a => nd x fun y => (traceForm_comm ..).trans (a y)⟩
  have k : ∀ x y : L, ⁅x, y⁆ ∈ derivedSeries F L 1 := fun _ _ => LieSubmodule.lie_mem_lie trivial trivial
  have d := abel nd (derivedSeries F L 1 ⊓ center F L) (fun x _ y b => b.2 x) inf_le_left
  have o : ∀ z, (∀ x ∈ derivedSeries F L 1, traceForm F L (Fin m → F) z x = 0) → z ∈ center F L := fun z a y =>
    nd _ fun w => (traceForm_apply_lie_apply' ..).trans (neg_eq_zero.2 (a _ (k _ _)))
  have c : IsCompl (derivedSeries F L 1) (center F L) := ⟨disjoint_iff.2 d, codisjoint_iff.2 (eq_top_iff.2 fun x _ => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
      (LinearMap.IsSymm.isRefl ⟨traceForm_comm F L (Fin m → F)⟩) (W := (derivedSeries F L 1).toSubmodule)).2
        (Submodule.disjoint_def.2 fun z a b => d.le ⟨a, o z fun w c => (traceForm_comm ..).trans (b w c)⟩)
          |>.sup_eq_top.ge (Submodule.mem_top (x := x)))
    exact (LieSubmodule.mem_sup _ _ _).2 ⟨u, p, v, o v fun w c => (traceForm_comm ..).trans (q w c), rfl⟩)⟩
  refine ⟨w562401 (M := Fin m → F) (fun x a => Subtype.ext (d.le ⟨x.2, o _ fun w c => a ⟨w, c⟩⟩)) fun x a =>
    Subtype.ext (d.le ⟨x.2, fun y => ?_⟩), c⟩
  obtain ⟨u, p, v, q, rfl⟩ := (LieSubmodule.mem_sup _ _ y).1 (c.sup_eq_top.ge trivial)
  rw [add_lie, ← lie_skew v, q, neg_zero, add_zero]
  exact congrArg Subtype.val (a ⟨u, p⟩)

end w581521.w260135.W
