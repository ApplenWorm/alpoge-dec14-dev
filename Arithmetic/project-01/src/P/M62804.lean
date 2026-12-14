import Mathlib

namespace w230523.N
open Matrix Module Finset
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n : Type} [Fintype n] [DecidableEq n]

section
variable {F : Type} [Field F]

theorem w906897 (y a r : Matrix n n F) : ((a * r - r * a) * y).trace = ((y * a - a * y) * r).trace := by
  rw [sub_mul, sub_mul, trace_sub, trace_sub, trace_mul_comm (a * r), trace_mul_comm (a * y),
    mul_assoc, mul_assoc]

theorem w648953 [IsAlgClosed F] [CharZero F] (S : Submodule ℚ F) {z : Matrix n n F}
    (B : Submodule F (Matrix n n F)) (R : Set (Matrix n n F))
    (hz : z ∈ Submodule.span F {w | ∃ a ∈ B, ∃ r ∈ R, w = a * r - r * a})
    (hB : ∀ a ∈ B, z * a - a * z ∈ B) (h : ∀ μ ∉ S, ∀ a ∈ B,
      a ∈ (LieModule.toEnd F _ (Matrix n n F) z).maxGenEigenspace μ → ∀ r ∈ R, (a * r).trace = 0)
    {μ : F} (hμ : z.charpoly.IsRoot μ) : μ ∈ S := by
  classical
  by_contra hS
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hS
  obtain ⟨X, hX⟩ : ∃ X : End F (n → F), X = toLin' z := ⟨_, rfl⟩
  have hX' : LieModule.toEnd F _ (n → F) z = X := hX ▸ LinearMap.ext fun _ => rfl
  have top := X.iSup_maxGenEigenspace_eq_top
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    X.independent_maxGenEigenspace top
  obtain ⟨y, hy⟩ : ∃ y : Matrix n n F, ∀ ν, ∀ v ∈ X.maxGenEigenspace ν, y *ᵥ v = (f ν : F) • v := by
    refine ⟨LinearMap.toMatrix' (DirectSum.toModule F F _ (fun ν => (f ν : F) •
      (X.maxGenEigenspace ν).subtype) ∘ₗ (LinearEquiv.ofBijective
        (DirectSum.coeLinearMap X.maxGenEigenspace) hds).symm.toLinearMap), fun ν v w573381 => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof X.maxGenEigenspace ν ⟨v, w573381⟩).symm,
      DirectSum.toModule_lof]
    rfl
  have h1 : ∀ a ∈ B, ∀ r ∈ R, ((y * a - a * y) * r).trace = 0 := fun a ha r hr => by
    rw [Submodule.eq_iSup_inf_genEigenspace (f := LieModule.toEnd F _ (Matrix n n F) z) ⊤ hB
      (End.iSup_maxGenEigenspace_eq_top _)] at ha
    refine Submodule.iSup_induction _ (motive := fun a => ((y * a - a * y) * r).trace = 0) ha
      (fun ν a ha => ?_) (by simp) fun a b ha hb => by
        rw [mul_add, add_mul a, add_sub_add_comm, add_mul, trace_add, ha, hb, add_zero]
    have : y * a - a * y = (f ν : F) • a := toLin'.injective (LinearMap.ext fun v => by
      refine Submodule.iSup_induction _ (motive := fun v => toLin' _ v = toLin' _ v)
        (top ▸ Submodule.mem_top (x := v)) (fun ν' v w573381 => ?_) (by simp) fun v w w573381 hw => by
          rw [map_add, map_add, w573381, hw]
      have h2 : a *ᵥ v ∈ X.maxGenEigenspace (ν + ν') :=
        hX' ▸ LieModule.lie_mem_maxGenEigenspace_toEnd ha.2 (hX' ▸ w573381)
      simp only [toLin'_apply, sub_mulVec, ← mulVec_mulVec, hy _ _ h2, hy _ _ w573381, smul_mulVec,
        mulVec_smul, map_add, Rat.cast_add, add_smul, add_sub_cancel_right])
    rw [this, smul_mul_assoc, trace_smul]
    by_cases hν : ν ∈ S
    · rw [show f ν = 0 from f2 hν, Rat.cast_zero, zero_smul]
    · rw [h ν hν a ha.1 ha.2 r hr, smul_zero]
  have h2 : (z * y).trace = 0 := by
    clear hB h hμ hX hX'
    induction hz using Submodule.span_induction with
    | mem w hw => obtain ⟨a, ha, r, hr, rfl⟩ := hw; rw [w906897, h1 a ha r hr]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, trace_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_mul_assoc, trace_smul, ha, smul_zero]
  have hm := fun ν => X.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) ν
  have w573381 : ∀ ν, ∀ v ∈ X.maxGenEigenspace ν, toLin' (z * y) v = (f ν : F) • X v := fun ν v w573381 => by
    rw [toLin'_apply, ← mulVec_mulVec, hy ν v w573381, mulVec_smul, hX, toLin'_apply]
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep X.independent_maxGenEigenspace
  have w304552 : ∀ ν, Set.MapsTo (toLin' (z * y)) (X.maxGenEigenspace ν) (X.maxGenEigenspace ν) :=
    fun ν v h => w573381 ν v h ▸ Submodule.smul_mem _ _ (hm ν h)
  rw [← trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict' hds fin w304552, sum_congr rfl (g := fun ν =>
      (f ν * finrank F (X.maxGenEigenspace ν)) • ν) fun ν _ => by
      rw [show (toLin' (z * y)).restrict (w304552 ν) = (f ν : F) • (LinearMap.id ∘ₗ X.restrict (hm ν)) from
        LinearMap.ext fun v => Subtype.ext (w573381 ν v v.2), map_smul,
        LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := LinearMap.id) ν (Commute.one_left _)
          (X.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap ν), LinearMap.trace_id,
        Rat.smul_def, smul_eq_mul]
      push_cast; ring] at h2
  have h3 := congrArg f h2
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, mul_right_comm _ _ (f _)] at h3
  have h4 : X.maxGenEigenspace μ ≠ ⊥ := ne_bot_of_le_ne_bot ((End.hasEigenvalue_iff_isRoot_charpoly
    X μ).2 (by rwa [hX, charpoly_toLin'])) ((X.genEigenspace μ).monotone le_top)
  exact mul_ne_zero (mul_ne_zero f1 f1) (Nat.cast_ne_zero.2 (mt Submodule.finrank_eq_zero.1 h4))
    ((sum_eq_zero_iff_of_nonneg fun ν _ => mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)).1 h3 μ
      (fin.mem_toFinset.2 h4))

theorem v747057 (I : Submodule F (Matrix n n F)) (hI : ∀ a ∈ I, ∀ b ∈ I, a * b - b * a ∈ I)
    (hn : ∀ a ∈ I, IsNilpotent a) {u : Matrix n n F} (hu : ∀ a ∈ I, ∃ b ∈ I, u * a = b * u)
    {z : Matrix n n F} (hz : z ∈ I) : (u * z).trace = 0 := by
  let L : LieSubalgebra F (Matrix n n F) := { I with lie_mem' := fun ha hb => hI _ ha _ hb }
  have : LieModule.IsNilpotent L (n → F) := (LieModule.isNilpotent_iff_forall' (R := F)).2 fun a =>
    (hn a a.2).map (toLinAlgEquiv' (R := F) (n := n))
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent F L (n → F)
  have h0 : ∀ i, ∀ a ∈ I, ∀ v ∈ LieModule.lowerCentralSeries F L (n → F) i,
      a *ᵥ v ∈ LieModule.lowerCentralSeries F L (n → F) (i + 1) := fun i a ha v w573381 => by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨a, ha⟩ : L)) w573381
  have h1 : ∀ i, ∀ v ∈ LieModule.lowerCentralSeries F L (n → F) i,
      u *ᵥ v ∈ LieModule.lowerCentralSeries F L (n → F) i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro v w573381
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at w573381
      induction w573381 using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, -, v, w573381, rfl⟩ := hw
        obtain ⟨b, hb, e⟩ := hu a a.2
        have := h0 i b hb _ (ih v w573381)
        rwa [mulVec_mulVec, ← e, ← mulVec_mulVec] at this
      | zero => simp
      | add a b _ _ ha hb => rw [mulVec_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mulVec_smul]; exact SMulMemClass.smul_mem c ha
  have h2 : ∀ v i, (u * z) ^ i *ᵥ v ∈ LieModule.lowerCentralSeries F L (n → F) i := fun v i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 _ _ (h0 i z hz _ ih)
  exact (isNilpotent_trace_of_isNilpotent (Matrix.isNilpotent_iff.2 fun v =>
    ⟨k, by simpa [hk] using h2 v k⟩)).eq_zero

theorem w870546 [IsAlgClosed F] {O K : Type} [CommRing O] [CommRing K] (ι : O →+* F)
    (hι : Function.Injective ι) (φ : O →+* K) (z : Matrix n n O)
    (h : ∀ μ, (z.map ι).charpoly.IsRoot μ → ∃ r, ι r = μ ∧ φ r = 0) : IsNilpotent (z.map φ) := by
  choose! r h1 h2 using h
  have hp := (z.map ι).charpoly_monic
  have e : z.charpoly = ((z.map ι).charpoly.roots.map fun μ =>
      Polynomial.X - Polynomial.C (r μ)).prod := Polynomial.map_injective ι hι (by
    rw [← charpoly_map, Polynomial.map_multiset_prod, Multiset.map_map]
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic hp).trans (congrArg _
      (Multiset.map_congr rfl fun μ hμ => ?_))
    simp [h1 μ (Polynomial.isRoot_of_mem_roots hμ)])
  have := (z.map φ).aeval_self_charpoly
  rw [charpoly_map, e, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl
    (g := fun _ => Polynomial.X) fun μ hμ => by simp [h2 μ (Polynomial.isRoot_of_mem_roots hμ)]]
    at this
  exact ⟨_, by simpa using this⟩

theorem w264280 {S T : Set (Matrix n n F)} {W : Submodule F (Matrix n n F)}
    (h : ∀ a ∈ S, ∀ b ∈ T, a * b - b * a ∈ W) {a b} (ha : a ∈ Submodule.span F S)
    (hb : b ∈ Submodule.span F T) : a * b - b * a ∈ W :=
  (Submodule.map₂_span_span F (LinearMap.mul F _ - (LinearMap.mul F _).flip) S T).trans_le
    (Submodule.span_le.2 (Set.image2_subset_iff.2 h)) (Submodule.apply_mem_map₂ _ ha hb)

theorem w418647 {S : Set (Matrix n n F)} {b} (h : ∀ a ∈ S, (a * b).trace = 0) {a}
    (ha : a ∈ Submodule.span F S) : (a * b).trace = 0 :=
  (Submodule.span_le (p := LinearMap.ker (traceLinearMap n F F ∘ₗ LinearMap.mulRight F b))).2 h ha

theorem v991666 [IsAlgClosed F] [CharZero F] {N U : Set (Matrix n n F)}
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N)
    (hU : ∀ u ∈ U, IsUnit u.det ∧ ∀ a ∈ N, ∃ b ∈ N, u * a = b * u)
    (H : ∀ z ∈ N, (∀ u ∈ U, (u * z).trace = 0) → z = 0)
    (hn : ∀ z ∈ N, (∀ w ∈ N, w * z - z * w = 0) → IsNilpotent z) {x} (hx : x ∈ N)
    (h : ∀ w ∈ N, (w * x).trace = 0) : x = 0 := by
  have sp := fun (S : Set (Matrix n n F)) a (h : a ∈ S) => Submodule.subset_span (R := F) h
  have st : ∀ (u) (S : Set (Matrix n n F)), (∀ a ∈ S, ∃ b ∈ S, u * a = b * u) →
      ∀ a ∈ Submodule.span F S, ∃ b ∈ Submodule.span F S, u * a = b * u := fun u S h a ha =>
    ((Submodule.span_le (p := ((Submodule.span F S).map (LinearMap.mulRight F u)).comap
      (LinearMap.mulLeft F u))).2 (fun a ha => (h a ha).imp fun b hb => ⟨sp _ _ hb.1, hb.2.symm⟩)
        ha).imp fun b hb => ⟨hb.1, hb.2.symm⟩
  let R := {r ∈ N | ∀ w ∈ N, (w * r).trace = 0}
  have w588463 : ∀ a ∈ N, ∀ r ∈ R, a * r - r * a ∈ R := fun a ha r hr =>
    ⟨hN a ha r hr.1, fun w hw => by rw [trace_mul_comm, w906897, hr.2 _ (hN w hw a ha)]⟩
  have w678882 : ∀ u ∈ U, ∀ r ∈ R, ∃ b ∈ R, u * r = b * u := fun u hu r hr => by
    obtain ⟨u0, u1⟩ := hU u hu
    obtain ⟨b, hb, e⟩ := u1 r hr.1
    refine ⟨b, ⟨hb, fun w hw => ?_⟩, e⟩
    obtain ⟨⟨a, ha⟩, e'⟩ := (LinearMap.injective_iff_surjective (f := (LinearMap.mulRight F u⁻¹ ∘ₗ
      LinearMap.mulLeft F u).restrict (p := Submodule.span F N) (q := Submodule.span F N)
        fun a ha => by
          obtain ⟨b, hb, e⟩ := st u N u1 a ha
          change u * a * u⁻¹ ∈ _
          rwa [e, mul_nonsing_inv_cancel_right _ _ u0])).1 (fun a b e => Subtype.ext (by
        have := congrArg (fun x => u⁻¹ * (x.1 * u)) e
        simpa [nonsing_inv_mul_cancel_right _ _ u0, nonsing_inv_mul_cancel_left _ _ u0] using this))
      ⟨w, sp _ _ hw⟩
    rw [← show u * a * u⁻¹ = w from congrArg Subtype.val e', mul_assoc, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc, ← e, nonsing_inv_mul_cancel_left _ _ u0]
    exact w418647 hr.2 ha
  have w355143 : ∀ a ∈ N, ∀ r ∈ R, a * r - r * a = 0 := fun a ha r hr => H _ (w588463 a ha r hr).1
    fun u hu => by
      have w774279 : ∀ w ∈ {w | ∃ a ∈ N, ∃ r ∈ R, w = a * r - r * a}, w ∈ R := by
        rintro _ ⟨a, ha, r, hr, rfl⟩; exact w588463 a ha r hr
      refine v747057 (Submodule.span F {w | ∃ a ∈ N, ∃ r ∈ R, w = a * r - r * a})
        (fun a ha b hb => w264280 (fun a ha b hb => sp _ _ (by exact ⟨a, (w774279 a ha).1, b, w774279 b hb, rfl⟩)) ha hb)
        (fun z hz => w870546 (RingHom.id F) Function.injective_id (RingHom.id F) z fun μ hμ =>
          ⟨μ, rfl, w648953 ⊥ (Submodule.span F N) R (Submodule.span_mono (by
            rintro _ ⟨a, ha, h⟩; exact ⟨a, sp _ _ ha, h⟩) hz) (fun a ha => w264280 (fun a ha b hb =>
              sp _ _ (hN a (w774279 a ha).1 b hb)) hz ha) (fun _ _ a ha _ r hr => w418647 hr.2 ha) hμ⟩)
        (st u _ ?_) (sp _ _ (by exact ⟨a, ha, r, hr, rfl⟩))
      rintro _ ⟨a, ha, r, hr, rfl⟩
      obtain ⟨a', ha', e⟩ := (hU u hu).2 a ha
      obtain ⟨r', hr', e'⟩ := w678882 u hu r hr
      exact ⟨_, ⟨a', ha', r', hr', rfl⟩, by
        rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, e, e', mul_assoc, mul_assoc, e, e',
          mul_assoc, mul_assoc]⟩
  have w886707 := fun a ha b hb => w264280 (S := R) (T := R) (W := ⊥) (fun a ha => w355143 a ha.1) (a := a) (b := b) ha hb
  refine H x hx fun u hu => v747057 (Submodule.span F R) (fun a ha b hb => bot_le (a := Submodule.span
    F R) (w886707 a ha b hb)) (fun z hz => ?_) (st u R (w678882 u hu)) (sp R _ ⟨hx, h⟩)
  induction hz using Submodule.span_induction with
  | mem r hr => exact hn r hr.1 fun w hw => w355143 w hw r hr
  | zero => exact .zero
  | add a b ha hb h1 h2 => exact Commute.isNilpotent_add (sub_eq_zero.1 (w886707 a ha b hb)) h1 h2
  | smul c a _ h1 => exact h1.smul c

theorem w036479 [IsAlgClosed F] [CharZero F] (O : ValuationSubring F)
    (hO : ∀ b : ℕ, b ≠ 0 → O.valuation b = 1) {z : Matrix n n F} {e : n × n → Matrix n n F}
    (he : ∀ p, e p = ∑ q : n × n, e p q.1 q.2 • e q)
    (h1 : ∀ p, e p * z - z * e p ∈ Submodule.span F (Set.range e))
    (h2 : ∀ p i j, O.valuation ((e p * z - z * e p) i j) < 1)
    (hz : z ∈ Submodule.span F (Set.range fun p : (n × n) × n × n => e p.1 * e p.2 - e p.2 * e p.1))
    {μ : F} (hμ : z.charpoly.IsRoot μ) : O.valuation μ < 1 := by
  have hB : ∀ a ∈ Submodule.span F (Set.range e), z * a - a * z ∈ Submodule.span F (Set.range e) :=
    fun a ha => w264280 (S := {z}) (by
      rintro _ rfl _ ⟨p, rfl⟩; exact neg_sub (e p * _) _ ▸ neg_mem (h1 p))
      (Submodule.mem_span_singleton_self z) ha
  have w681963 : ∀ a ∈ Submodule.span F (Set.range e), a = ∑ q : n × n, a q.1 q.2 • e q := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨p, rfl⟩ := ha; exact he p
    | zero => simp
    | add a b _ _ ha hb => simp only [Matrix.add_apply, add_smul, sum_add_distrib, ← ha, ← hb]
    | smul c a _ ha => simp only [Matrix.smul_apply, smul_assoc, ← smul_sum, ← ha]
  refine w648953 (z := z)
    { carrier := {x | O.valuation x < 1}
      add_mem' := fun ha hb => O.valuation.map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change O.valuation _ < 1
        rw [Rat.smul_def, Rat.cast_def, map_mul, map_div₀, hO _ c.den_nz, div_one]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O _))).trans_lt hx }
    _ (Set.range e) (Submodule.span_mono ?_ hz) hB (fun ν hν a ha h r _ => ?_) hμ
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨p.1, rfl⟩, _, ⟨p.2, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 h
  suffices a = 0 by simp [this]
  clear h
  induction k generalizing a with
  | zero => exact hk
  | succ k ih =>
    have h3 : z * a - a * z - ν • a = 0 := ih _ (sub_mem (hB a ha) (Submodule.smul_mem _ ν ha)) hk
    by_contra h0
    obtain ⟨i, j, h4⟩ : ∃ i j, a i j ≠ 0 := by simpa [← Matrix.ext_iff] using h0
    obtain ⟨p, -, hp⟩ := exists_max_image univ (fun p : n × n => O.valuation (a p.1 p.2))
      ⟨(i, j), mem_univ _⟩
    have h5 := ((Valuation.pos_iff _).2 h4).trans_le (hp (i, j) (mem_univ _))
    have w911673 : -(ν * a p.1 p.2) = ∑ q : n × n, a q.1 q.2 * (e q * z - z * e q) p.1 p.2 := by
      have : -(ν • a) = ∑ q : n × n, a q.1 q.2 • (e q * z - z * e q) := by
        simp only [smul_sub, sum_sub_distrib]
        simp only [← smul_mul_assoc _ (e _), ← mul_smul_comm _ z, ← sum_mul, ← mul_sum, ← w681963 a ha,
          ← sub_eq_zero.1 h3, neg_sub]
      simpa only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply] using
        congrFun (congrFun this p.1) p.2
    have h7 := O.valuation.map_sum_lt h5.ne' (s := univ) (f := fun q : n × n => a q.1 q.2 *
      (e q * z - z * e q) p.1 p.2) fun q _ => by
        rw [map_mul]
        exact (mul_le_mul_left (hp q (mem_univ _)) _).trans_lt (mul_lt_of_lt_one_right h5 (h2 _ _ _))
    rw [← w911673, Valuation.map_neg, map_mul] at h7
    exact h7.not_ge (le_mul_of_one_le_left' (not_lt.1 hν))

end

theorem v202846 {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime] (hP : ∀ b : ℕ, b ≠ 0 → (b : A) ∉ P)
    {N U : Set (Matrix n n A)} (hN : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N)
    {e : n × n → Matrix n n A} (e1 : ∀ p, e p ∈ N) (e2 : ∀ w ∈ N, w = ∑ q : n × n, w q.1 q.2 • e q)
    (w694113 : ∀ z ∈ N, ∃ m ∈ nonZeroDivisors A, ∃ c : (n × n) × n × n → A,
      m • z = ∑ p, c p • (e p.1 * e p.2 - e p.2 * e p.1))
    (hU : ∀ u ∈ U, u.det ∉ P ∧ ∀ a ∈ N, ∃ b ∈ N, ∀ i j, (u * a - b * u) i j ∈ P)
    (H : ∀ z ∈ N, (∀ u ∈ U, (u * z).trace ∈ P) → ∀ i j, z i j ∈ P) {x} (hx : x ∈ N)
    (h : ∀ w ∈ N, (w * x).trace ∈ P) (i j) : x i j ∈ P := by
  obtain ⟨P₀, h0, h1⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := P))
  have := h0.1.1
  obtain ⟨L, _, _, f, hf⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (f : A →+* L),
      ∀ a, f a = 0 → a ∈ P₀ := ⟨AlgebraicClosure P₀.ResidueField, inferInstance, inferInstance,
    (algebraMap P₀.ResidueField _).comp (algebraMap A _), fun a ha =>
      Ideal.algebraMap_residueField_eq_zero.1 ((map_eq_zero (algebraMap P₀.ResidueField _)).1 ha)⟩
  obtain ⟨O, ψ, w997924, w693812⟩ : ∃ (O : ValuationSubring L) (ψ : A →+* O), (∀ a, (ψ a : L) = f a) ∧
      ∀ a, ψ a ∈ IsLocalRing.maximalIdeal O ↔ a ∈ P := by
    obtain ⟨O, h2, h3⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift
      (S := Localization.AtPrime P) (M := P.primeCompl) (g := f) fun y =>
        Ne.isUnit fun h => y.2 (h1 (hf _ h)))
    refine ⟨O, (RingHom.codRestrict _ O.toSubring h2).comp (algebraMap A _),
      fun a => IsLocalization.lift_eq _ a, fun a => Iff.trans ?_
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P a)⟩
    exact not_congr (isUnit_map_iff (RingHom.codRestrict _ O.toSubring h2) _)
  obtain ⟨F, _, _, ρ, hρ⟩ : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (ρ : O →+* F),
      ∀ a, ρ a = 0 ↔ a ∈ IsLocalRing.maximalIdeal O :=
    ⟨AlgebraicClosure (IsLocalRing.ResidueField O), inferInstance, inferInstance,
      (algebraMap (IsLocalRing.ResidueField O) _).comp (IsLocalRing.residue O), fun a =>
        (map_eq_zero (algebraMap (IsLocalRing.ResidueField O) _)).trans
          (IsLocalRing.residue_eq_zero_iff a)⟩
  have w456038 : ∀ a, ρ.comp ψ a = 0 ↔ a ∈ P := fun a => (hρ _).trans (w693812 a)
  have w475049 : ∀ a, O.valuation (f a) < 1 ↔ a ∈ P := fun a =>
    (w997924 a ▸ O.valuation_lt_one_iff (ψ a)).symm.trans (w693812 a)
  have w303567 : ∀ w : Matrix n n A, (ρ.comp ψ).mapMatrix w = 0 ↔ ∀ i j, w i j ∈ P := fun w => by
    simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, w456038]
  have w824431 : ∀ a b : Matrix n n A, ((ρ.comp ψ).mapMatrix a * (ρ.comp ψ).mapMatrix b).trace = 0 ↔
      (a * b).trace ∈ P := fun a b => by
    rw [← map_mul, ← w456038, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]
  have w353047 : ∀ (c : A) (w : Matrix n n A), f.mapMatrix (c • w) = f c • f.mapMatrix w :=
    fun c w => Matrix.ext fun i j => map_mul f _ _
  have : CharZero F := charZero_of_inj_zero fun b hb => by_contra fun h =>
    hP b h ((w456038 _).1 ((map_natCast _ b).trans hb))
  have : CharZero L := charZero_of_inj_zero fun b hb => by_contra fun h =>
    hP b h (h1 (hf _ ((map_natCast _ b).trans hb)))
  have w629055 : ∀ w ∈ N, f.mapMatrix w = ∑ q : n × n, f (w q.1 q.2) • f.mapMatrix (e q) := fun w hw =>
    (congrArg _ (e2 w hw)).trans (by simp only [map_sum, w353047])
  refine (w303567 x).1 (v991666 (N := (ρ.comp ψ).mapMatrix '' N) (U := (ρ.comp ψ).mapMatrix '' U) ?_ ?_
    ?_ ?_ ⟨x, hx, rfl⟩ (Set.forall_mem_image.2 fun w hw => (w824431 _ _).2 (h w hw))) i j
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨_, hN a ha b hb, by rw [map_sub, map_mul, map_mul]⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨Ne.isUnit fun h => (hU u hu).1 ((w456038 _).1 ((RingHom.map_det _ _).trans h)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, e⟩ := (hU u hu).2 a ha
    exact ⟨_, ⟨b, hb, rfl⟩, by rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, (w303567 _).2 e]⟩
  · rintro _ ⟨z, hz, rfl⟩ h
    exact (w303567 z).2 (H z hz fun u hu => (w824431 _ _).1 (h _ ⟨u, hu, rfl⟩))
  · rintro _ ⟨z, hz, rfl⟩ h
    refine w870546 O.subtype Subtype.val_injective ρ (z.map ψ) fun μ hμ => ?_
    rw [show (z.map ψ).map O.subtype = f.mapMatrix z from Matrix.ext fun i j => w997924 _] at hμ
    obtain ⟨m, hm, c, hc⟩ := w694113 z hz
    have := w036479 O (fun b hb => ((O.valuation_le_one_iff _).2 (natCast_mem O b)).antisymm
      (not_lt.1 fun h => hP b hb ((w475049 _).1 (by rwa [map_natCast])))) (e := fun p => f.mapMatrix (e p))
      (fun p => w629055 _ (e1 p)) (fun p => by
        rw [← map_mul, ← map_mul, ← map_sub, w629055 _ (hN _ (e1 p) z hz)]
        exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))
      (fun p i j => by
        rw [← map_mul, ← map_mul, ← map_sub]
        exact (w475049 _).2 ((w303567 _).1 (by rw [map_sub, map_mul, map_mul, h _ ⟨_, e1 p, rfl⟩]) i j))
      ((Submodule.smul_mem_iff _ fun h => notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
        (hf m h) h0 hm).1 (by
          simp only [← w353047 m, hc, map_sum, w353047 (c _), map_sub, map_mul]
          exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))) hμ
    exact ⟨⟨μ, (O.valuation_le_one_iff _).1 this.le⟩, rfl,
      (hρ _).2 ((O.valuation_lt_one_iff _).2 this)⟩

end w230523.N
