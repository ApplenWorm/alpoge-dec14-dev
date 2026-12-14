import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.LT.R
open LieAlgebra LieModule Module

section
variable {L M : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
  [LieModule ℂ L M] [FiniteDimensional ℂ M]
omit [FiniteDimensional ℂ L] [LieAlgebra ℂ L] [LieModule ℂ L M] in
theorem w112052 (G : LieSubmodule ℂ L M) {f : End ℂ M} {g : End ℂ G} (e : ∀ m, (g m : M) = f m) (h : ∀ m ∈ G, ∃ k, (f ^ k) m = 0) :
    LinearMap.trace ℂ G g = 0 := by
  refine (LinearMap.isNilpotent_trace_of_isNilpotent (End.isNilpotent_iff_of_finite.2 fun m => ?_)).eq_zero
  refine (h m m.2).imp fun k a => Subtype.ext (Eq.trans ?_ a)
  clear a
  induction k with
  | zero => rfl
  | succ k i => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, e, i]
omit [FiniteDimensional ℂ L] in
theorem w179504 {n : L} (h : n ∈ lowerCentralSeries ℂ L L 1) (c : ∀ y : L, ⁅n, ⁅n, y⁆⁆ = 0) : IsNilpotent (toEnd ℂ L M n) := by
  have z : ∀ χ, (toEnd ℂ L M n).maxGenEigenspace χ ≤ (toEnd ℂ L M n).maxGenEigenspace 0 := fun χ => by
    rcases eq_or_ne χ 0 with rfl | d
    · rfl
    let G : LieSubmodule ℂ L M := ⟨(toEnd ℂ L M n).maxGenEigenspace χ, fun {y m} k => by
      simpa using lie_mem_maxGenEigenspace_toEnd (χ₁ := (0 : ℂ)) (y := y)
        ((End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simp [pow_two, c]⟩) k⟩
    have q := w112052 G (f := toEnd ℂ L M n - χ • 1) (g := toEnd ℂ L G n - χ • 1) (fun _ => rfl)
      fun m a => (End.mem_maxGenEigenspace _ _ _).1 a
    rw [map_sub, trace_toEnd_eq_zero_of_mem_lcs ℂ L G le_rfl h, map_smul, LinearMap.trace_one] at q
    have : finrank ℂ G = 0 := by simpa [d] using q
    exact ((Submodule.finrank_eq_zero (S := G.toSubmodule)).1 this).le.trans bot_le
  refine End.isNilpotent_iff_of_finite.2 fun m => ?_
  simpa using (End.mem_maxGenEigenspace _ _ _).1 (iSup_le z ((End.iSup_maxGenEigenspace_eq_top _).ge (Submodule.mem_top (x := m))))
theorem abel (nd : ∀ x, (∀ y, traceForm ℂ L M x y = 0) → x = 0) (I : LieIdeal ℂ L) (a : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0)
    (d : I ≤ lowerCentralSeries ℂ L L 1) : I = ⊥ := by
  have : LieModule.IsNilpotent I M := (LieModule.isNilpotent_iff_forall' (R := ℂ)).2 fun x =>
    w179504 (M := M) (n := x.1) (d x.2) fun y => a _ x.2 _ (lie_mem_left ℂ L I _ _ x.2)
  obtain ⟨k, e⟩ := LieModule.IsNilpotent.nilpotent ℂ I M
  refine eq_bot_iff.2 fun x m => nd x fun y => (LinearMap.isNilpotent_trace_of_isNilpotent ⟨k, LinearMap.ext fun v => ?_⟩).eq_zero
  have : ∀ j, ((toEnd ℂ L M x ∘ₗ toEnd ℂ L M y) ^ j) v ∈ I.lcs M j := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ', LieIdeal.lcs_succ]; exact LieSubmodule.lie_mem_lie m (LieSubmodule.lie_mem _ i)
  have := this k
  rwa [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_lcs_eq, e] at this
theorem w780968 (nd : ∀ x, (∀ y, traceForm ℂ L M x y = 0) → x = 0) (s : ∀ I : LieIdeal ℂ L, I = ⊥ ∨ I = ⊤) {μ : L} (d : μ ≠ 0)
    (c : ∀ m : M, ⁅μ, ⁅μ, ⁅μ, m⁆⁆⁆ = ⁅μ, m⁆) (m : M) :
    ∃ z : M, (∀ x : L, ⁅x, z⁆ = 0) ∧ m - z ∈ Submodule.span ℂ {v | ∃ (x : L) (w : M), ⁅x, w⁆ = v} := by
  have : Nontrivial L := ⟨_, _, d⟩
  set B := traceForm ℂ L M with hB
  have n : B.Nondegenerate := ⟨nd, fun x a => nd x fun y => (traceForm_comm ..).trans (a y)⟩
  let b := finBasis ℂ L
  let b' := B.dualBasis n b
  have e1 : ∀ x, x = ∑ j, B x (b j) • b' j := fun x => by simpa [b'] using (b'.sum_repr x).symm
  have e2 : ∀ x, x = ∑ j, B (b' j) x • b j := fun x => by
    refine (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp [b', LinearMap.BilinForm.apply_dualBasis_left]
  let Ω := ∑ j, toEnd ℂ L M (b j) * toEnd ℂ L M (b' j)
  have o : ∀ v, Ω v = ∑ j, ⁅b j, ⁅b' j, v⁆⁆ := fun v => by simp [Ω]
  have cm : ∀ y, Commute Ω (toEnd ℂ L M y) := fun y => LinearMap.ext fun v => by
    have : ∑ j, ⁅⁅y, b j⁆, ⁅b' j, v⁆⁆ + ∑ j, ⁅b j, ⁅⁅y, b' j⁆, v⁆⁆ = 0 := by
      conv_lhs => enter [1, 2, j]; rw [e2 ⁅y, b j⁆]
      conv_lhs => enter [2, 2, j]; rw [e1 ⁅y, b' j⁆]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, hB, traceForm_apply_lie_apply', neg_smul, Finset.sum_neg_distrib,
        neg_lie, lie_neg]
      rw [Finset.sum_comm, add_neg_cancel]
    rw [End.mul_apply, End.mul_apply, o, o, toEnd_apply_apply, toEnd_apply_apply, lie_sum]
    simp only [leibniz_lie y, lie_add, Finset.sum_add_distrib]
    rw [← add_assoc, this, zero_add]
  obtain ⟨k, w456038, w475049⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow Ω).and (Filter.eventually_ge_atTop 1)).exists
  let K : LieSubmodule ℂ L M := ⟨LinearMap.ker (Ω ^ k), fun {y v} a =>
    (LinearMap.congr_fun ((cm y).pow_left k).eq v).trans (by rw [End.mul_apply, LinearMap.mem_ker.1 a, map_zero])⟩
  obtain ⟨l, l1⟩ := End.exists_eigenvalue ((B.toDual n).symm.toLinearMap ∘ₗ traceForm ℂ L K)
  obtain ⟨v, v1⟩ := l1.exists_hasEigenvector
  let I : LieIdeal ℂ L := ⟨LinearMap.ker (traceForm ℂ L K - l • B), fun {y x} a => LinearMap.ext fun w => by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 a) ⁅y, w⁆
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hB, traceForm_apply_lie_apply', LinearMap.zero_apply, smul_eq_mul] at this ⊢
    linear_combination -this⟩
  have i : ∀ x y, traceForm ℂ L K x y = l * B x y := fun x y => by
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 (((s I).resolve_left fun z => v1.2 (z.le (show v ∈ I from
      sub_eq_zero.2 (((B.toDual n).symm_apply_eq.1 v1.apply_eq_smul).trans (map_smul _ _ _))))).ge (LieSubmodule.mem_top x))) y
    simpa [sub_eq_zero] using this
  have t := w112052 K (f := Ω) (g := ∑ j, toEnd ℂ L K (b j) ∘ₗ toEnd ℂ L K (b' j)) (fun v => by simp [o]) fun _ a => ⟨k, a⟩
  simp only [map_sum, ← traceForm_apply_apply, i, b', LinearMap.BilinForm.apply_dualBasis_right n ⟨traceForm_comm ℂ L M⟩] at t
  have w702372 : l = 0 := by simpa [finrank_pos.ne'] using t
  have p : IsIdempotentElem (toEnd ℂ L K μ * toEnd ℂ L K μ) := LinearMap.ext fun v => Subtype.ext (c _)
  have p0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff p).1 ((i μ μ).trans (by rw [w702372, zero_mul]))
  have z : LieModule.ker ℂ L K = ⊤ := (s _).resolve_left fun z => d (z.le ((LieModule.mem_ker ..).2 fun v => Subtype.ext
    ((c _).symm.trans (congrArg Subtype.val (LinearMap.congr_fun p0 ⁅μ, v⁆)))))
  obtain ⟨u, u1, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (w456038.sup_eq_top.ge (Submodule.mem_top (x := m)))
  refine ⟨u, fun x => congrArg Subtype.val ((LieModule.mem_ker ..).1 (z.ge (LieSubmodule.mem_top x)) ⟨u, u1⟩), ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le w475049
  rw [add_sub_cancel_left, pow_add, pow_one, End.mul_apply, o]
  exact sum_mem fun j _ => Submodule.subset_span ⟨_, _, rfl⟩
omit [FiniteDimensional ℂ L] in
theorem w734510 {h e f : L} (t : IsSl2Triple h e f) (P : ℤ → Set M) (w855738 : ∀ j, ∀ v ∈ P j, ⁅e, v⁆ ∈ P (j + 1))
    (pf : ∀ j, ∀ v ∈ P j, ⁅f, v⁆ ∈ P (j - 1)) {v : M} (a : v ∈ P 0) (d : v ≠ 0) {c : ℂ} (w : ⁅h, v⁆ = c • v) :
    ∃ k : ℤ, c = k ∧ (0 ≤ k → ∃ u ∈ P (-k), u ≠ 0) := by
  classical
  have x : ∃ i, (toEnd ℂ L M e ^ (i + 1)) v = 0 := by
    by_contra! n
    refine (toEnd ℂ L M h).finite_hasEigenvalue.not_infinite (Set.infinite_of_injective_forall_mem
      (f := fun i : ℕ => c + 2 * (i + 1 : ℕ)) (fun i j q => by simpa using q) fun i => ?_)
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (t.lie_h_pow_toEnd_e w _), n i⟩
  have p : t.HasPrimitiveVectorWith ((toEnd ℂ L M e ^ Nat.find x) v) (c + 2 * Nat.find x) :=
    ⟨by cases q : Nat.find x with
        | zero => exact d
        | succ i => exact Nat.find_min x (q ▸ i.lt_succ_self),
      t.lie_h_pow_toEnd_e w _, (IsSl2Triple.lie_e_pow_toEnd_e _).trans (Nat.find_spec x)⟩
  generalize Nat.find x = i at p
  obtain ⟨n, q⟩ := p.exists_nat
  have m1 : ∀ j : ℕ, (toEnd ℂ L M e ^ j) v ∈ P j := fun j => by
    induction j with
    | zero => exact a
    | succ j i => rw [pow_succ']; exact w855738 _ _ i
  have w066881 : ∀ j : ℕ, (toEnd ℂ L M f ^ j) ((toEnd ℂ L M e ^ i) v) ∈ P (i - j) := fun j => by
    induction j with
    | zero => simpa using m1 i
    | succ j i => rw [pow_succ', Nat.cast_succ, ← sub_sub]; exact pf _ _ i
  refine ⟨n - 2 * i, by push_cast; linear_combination q, fun z => ⟨_, ?_, p.pow_toEnd_f_ne_zero_of_eq_nat q (n.sub_le i)⟩⟩
  convert w066881 _ using 2
  omega
omit [FiniteDimensional ℂ L] in
theorem v383748 {h e f : L} (t : IsSl2Triple h e f) (P : ℤ → Set M) (w855738 : ∀ j, ∀ v ∈ P j, ⁅e, v⁆ ∈ P (j + 1))
    (pf : ∀ j, ∀ v ∈ P j, ⁅f, v⁆ ∈ P (j - 1)) {v : M} (a : v ∈ P 0) (d : v ≠ 0) {c : ℂ} (w : ⁅h, v⁆ = c • v) :
    ∃ k : ℤ, c = k ∧ ∃ u ∈ P (-k), u ≠ 0 := by
  obtain ⟨k, rfl, q⟩ := w734510 t P w855738 pf a d w
  refine ⟨k, rfl, (le_total 0 k).elim q fun z => ?_⟩
  obtain ⟨k', e', q⟩ := w734510 t.symm (fun j => P (-j)) (fun j v a => by rw [neg_add']; exact pf _ _ a)
    (fun j v a => by rw [neg_sub', sub_neg_eq_add]; exact w855738 _ _ a) a d (c := -k) (by rw [neg_lie, w, neg_smul])
  obtain rfl : -k = k' := by exact_mod_cast e'
  simpa using q (by omega)
omit [FiniteDimensional ℂ L] in
theorem low {h e f : L} (t : IsSl2Triple h e f) {v : M} {k : ℤ} (w : ⁅h, v⁆ = (k : ℂ) • v) (z : ⁅f, v⁆ = 0) (p : 0 < k) : v = 0 := by
  by_contra d
  obtain ⟨n, q⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -(k : ℂ)) ⟨d, by rw [neg_lie, w, neg_smul], z⟩
  have : -k = n := by exact_mod_cast q
  omega
end

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
def w982008 (𝔯 : LieSubalgebra ℂ 𝔤) : Prop := ∀ x ∈ 𝔯, (∀ y ∈ 𝔯, killingForm ℂ 𝔤 x y = 0) → x = 0
omit [FiniteDimensional ℂ 𝔤] in
theorem w982008.v159054 {𝔯 : LieSubalgebra ℂ 𝔤} (n : w982008 𝔯) (x : 𝔯) (a : ∀ y, traceForm ℂ 𝔯 𝔤 x y = 0) : x = 0 :=
  Subtype.ext (n x x.2 fun y m => a ⟨y, m⟩)
theorem w825663 {𝔯 : LieSubalgebra ℂ 𝔤} (n : w982008 𝔯) {a b : 𝔤} (ha : a ∈ 𝔯) (hb : b ∈ 𝔯) (d : ⁅a, b⁆ ≠ 0) :
    ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ IsKilling ℂ 𝔰 ∧ 𝔯.normalizer ≤ 𝔰.normalizer ∧ 𝔰 ≤ 𝔯 := by
  let D := Submodule.span ℂ {v | ∃ x ∈ 𝔯, ∃ y ∈ 𝔯, ⁅x, y⁆ = v}
  have m : ∀ x ∈ 𝔯, ∀ y ∈ 𝔯, ⁅x, y⁆ ∈ D := fun x a y b => Submodule.subset_span ⟨x, a, y, b, rfl⟩
  have l : D ≤ (lowerCentralSeries ℂ 𝔯 𝔯 1).toSubmodule.map 𝔯.toSubmodule.subtype := Submodule.span_le.2 (by
    rintro _ ⟨x, a, y, b, rfl⟩
    exact ⟨⁅(⟨x, a⟩ : 𝔯), (⟨y, b⟩ : 𝔯)⁆, LieSubmodule.lie_mem_lie trivial trivial, rfl⟩)
  have r : ∀ x ∈ D, x ∈ 𝔯 := fun x a => by obtain ⟨y, _, rfl⟩ := l a; exact y.2
  let 𝔰 : LieSubalgebra ℂ 𝔤 := ⟨D, fun u v => m _ (r _ u) _ (r _ v)⟩
  let Z : LieIdeal ℂ 𝔯 :=
    { carrier := {z | z.1 ∈ D ∧ ∀ y ∈ D, ⁅y, z.1⁆ = 0}
      add_mem' := fun u v => ⟨add_mem u.1 v.1, fun y k => by simp [u.2 y k, v.2 y k]⟩
      zero_mem' := ⟨zero_mem _, fun y _ => lie_zero y⟩
      smul_mem' := fun c _ u => ⟨D.smul_mem c u.1, fun y k => by simp [u.2 y k]⟩
      lie_mem := fun {x z} u => ⟨m _ x.2 _ z.2, fun y k => by
        rw [LieSubalgebra.coe_bracket, leibniz_lie, u.2 y k, u.2 _ (m _ (r _ k) _ x.2), lie_zero, add_zero]⟩ }
  have z : ∀ x : 𝔰, (∀ y ∈ D, ⁅y, x.1⁆ = 0) → x = 0 := fun x k => Subtype.ext (congrArg (Subtype.val : 𝔯 → 𝔤)
    ((abel n.v159054 Z (fun x a y b => Subtype.ext (b.2 _ a.1)) fun x a => by
      obtain ⟨y, u, v⟩ := l a.1
      exact Subtype.ext v ▸ u).le (show ⟨x, r _ x.2⟩ ∈ Z from ⟨x.2, k⟩)))
  have : HasTrivialRadical ℂ 𝔰 := (hasTrivialRadical_iff_no_abelian_ideals ℂ 𝔰).2 fun I _ => eq_bot_iff.2 fun x k =>
    z x fun y u => congrArg Subtype.val ((abel (M := 𝔤) (fun x a => z x fun y u => n _ (𝔯.lie_mem (r _ u) (r _ x.2)) fun w v =>
      (traceForm_apply_lie_apply' ..).trans (neg_eq_zero.2 (a ⟨_, m _ (r _ u) _ v⟩))) (I ⊓ _) (fun x a y b =>
      congrArg Subtype.val (trivial_lie_zero I I ⟨x, a.1⟩ ⟨y, b.1⟩)) inf_le_right).le
      (show ⁅(⟨y, u⟩ : 𝔰), x⁆ ∈ _ from ⟨I.lie_mem k, LieSubmodule.lie_mem_lie trivial trivial⟩))
  refine ⟨𝔰, fun e => d (e.le (m a ha b hb)), inferInstance, fun x k => (LieSubalgebra.mem_normalizer_iff _ x).2 fun y (u : y ∈ D) => ?_, r⟩
  rw [LieSubalgebra.mem_normalizer_iff] at k
  refine (Submodule.span_le.2 ?_ : D ≤ D.comap (ad ℂ 𝔤 x)) u
  rintro _ ⟨y, a, w, b, rfl⟩
  change ⁅x, ⁅y, w⁆⁆ ∈ D
  rw [leibniz_lie]
  exact D.add_mem (m _ (k _ a) _ b) (m _ a _ (k _ b))

end w581521.LT.R
