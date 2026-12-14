import P.M13032

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A.K
open Matrix w581521.L Module Polynomial
open w581521.w209888 (w579530 wt v817048 w831843 w415322 w219048 v212767 w505629 w985757)
open Algebra (adjoin)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {A M N : w427199 n K} {V W I w206272 : w579530 n K} {a b c s h u v w x y z : w295602 n K}
  {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
variable (L I) in
def v413950 : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem w344644 : x ∈ w831843 L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, w605519 x, neg_mem_iff]
omit [CharZero K] in
theorem w856195 : w831843 L I = ⊤ ↔ v413950 L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => w344644)
omit [CharZero K] in
theorem v413950.r (i : v413950 L I) (m : x ∈ I) (y : w295602 n K) : ad L K x *ᵥ y ∈ I := by rw [w605519]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem v989340 (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, w496529 L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, w496529 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, w780697⟩ := w582146 V nd z
  refine ⟨u, u1, fun w d => ⟨w780697 w d, nd _ (by rw [w550753, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [w605519, map_neg, LinearMap.neg_apply, w090977, neg_neg]
  exact w780697 _ (s w d x f)
variable (L I a) in
def w268332 : w579530 n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (w447472 L K)
include w513829
theorem w403617 (d : v593690 A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  w492796 w513829 (d (LinearMap.eqLocus (w447472 L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ w447472 L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : v593690 (ad L K s)) (f : K →+ K) : ∃ t, w751243 (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := w732004 (ad L K s) f
  obtain ⟨t, rfl⟩ := w403617 w513829 d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [v511422, g, g', w758509, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', w758509, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem w464245 (d : v593690 (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : w295602 n K), k ≠ 0 ∧ v817048 L t = ⊤ ∧ w751243 (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, w450000⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep w513829 d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero w450000, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, w309092.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact w033576.2 (w399985 (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem w378108 {m : ℕ} (e : Basis (Fin m) K (w295602 n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  w304938 w513829 (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := w760178 L x) (f₂ := w760178 L y) k)))
theorem w894574 (d : v593690 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → w496529 L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.v072991
  refine w378108 w513829 e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, w611040, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep w513829 d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((w767590 e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((w891079 s u).symm.trans (k u (d.v509008 g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem w421736 (d : v593690 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → v817048 L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.v072991
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (w760178 L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((w395428
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, w702372, g, g'⟩ := w464245 w513829 d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.v509008 g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [w758509, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 w702372)]⟩)
  rwa [w378108 w513829 e fun i => (f i).trans (congrFun g' i).symm]
theorem v675756 (d : v593690 (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ v817048 L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, w450000, f, g⟩ := w464245 w513829 d φ
  obtain ⟨M, -, l⟩ := w732004 (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.v509008 g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 w450000) (Rat.cast_ne_zero.2 (e ⟨μ, w309092.2 ⟨v, v0, o⟩, m0⟩)))]
theorem w635027 [IsAlgClosed K] (b : w295602 n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ v593690 (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, w624511⟩ : ∃ S ∈ adjoin K {ad L K b}, v593690 S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, w450410 (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at w624511
  have w131407 : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, w066881⟩ := s2.v308409 (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, w624511⟩).isUnit_one_add
    have w482155 := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, w611040, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := v511422 (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, w512220, w758509, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, w482155, ← mulVec_mulVec, ← w066881, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (w131407 μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (w131407 ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := w403617 w513829 s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [w624511, zero_mulVec]) (by rw [w624511, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, w758509, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [w550753, e, add_sub_cancel_right, w624511]⟩

variable (i : v413950 L I)
include i
theorem w205678 (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := w490907 w513829 fun z => (w891079 w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem w664541 : ∀ w ∈ I, (∀ y ∈ I, w496529 L w y = 0) → w = 0 := fun _ m e => w205678 w513829 i m fun y f => w820623 (w490907 w513829 fun z => by
  rw [w090977, e _ (i.r f z), neg_zero])
theorem w321762 (z : w295602 n K) : ∃ u ∈ I, ∀ w ∈ I, w496529 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  v989340 (fun x _ => i x) (w664541 w513829 i) (i z)
theorem w172353 (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, w780697⟩ := w321762 w513829 i s
  rwa [sub_eq_zero.1 (w128633 w513829 (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := w321762 w513829 i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (w780697 v v1).2, w550753, sub_mulVec, w063307 w513829 e (w820623 (v2 b m).2),
    w820623 (v2 u u1).2, sub_self, add_zero]
variable (d : v593690 (ad L K a))
include d
theorem w910997 (m : s ∈ w268332 L I a) (e : ∀ t ∈ w268332 L I a, w496529 L s t = 0) : s = 0 :=
  w894574 w513829 (d.v376620 m.2) fun t f => e t ⟨w172353 w513829 i m.1 f, w547646 m.2 f⟩
variable [IsAlgClosed K] (le : w206272 ≤ I) (w845128 : a ∈ w206272)
  (w382937 : ∀ b ∈ w206272, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le w845128 w382937
theorem v537254 (m : b ∈ w206272) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ w268332 L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, w624511⟩ := w635027 w513829 b
  refine ⟨s, ⟨w172353 w513829 i (le m) s1, ?_⟩, w624511⟩
  have w537118 := w063307 w513829 s1 (w820623 e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [v511422, w820623 w537118, w611040, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have w379032 : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨w309092.2 ⟨v, f, g.1⟩, w309092.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (w379032.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) w379032).infinite_compl.nonempty
  have w942729 := (w652621 w513829 (x := a + τ • s) (y := a + τ • b) (by
    simp only [w512220, w758509, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, w567354, e, w537118, w063307 w513829 s1 (w567354 b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, w758509]; exact w624511.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le w379032).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, w942729, ← mem_spectrum_iff_isRoot_charpoly]
      exact w309092.2 ⟨v, f, by rw [w512220, w758509, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((w382937 _ (add_mem w845128 (w206272.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, w579066, f⟩ := w309092.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := w448031 (st μ) (End.mem_eigenspace_iff.2 f) w579066
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (w379032.image _))))) w379032
  refine d.v509008 (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := w448031 (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.v308409 ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem w776193 (st : ∀ y ∈ w206272, ad L K a *ᵥ y ∈ w206272) : ∀ b ∈ w206272 ⊔ w268332 L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ w268332 L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ w206272 ⊔ w268332 L I a, w496529 L y (b - s) = 0 := by
  have ta : ∀ s ∈ w268332 L I a, ad L K a *ᵥ s = 0 := fun s m => w820623 (w063307 w513829 m.2 (w567354 a))
  have c1 : ∀ b ∈ w206272 ⊔ w268332 L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ w268332 L I a, (b - s ∈ w206272 ⊔ w268332 L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := v537254 w513829 i d le w845128 w382937 f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ w268332 L I a, w496529 L t x = 0 := fun x e k t m =>
    w999931 (w063307 w513829 m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, w624511⟩, w886459⟩ := c1 b m e
  refine ⟨s, s1, w886459, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, w066881⟩ := d.w883369
  have st' : ∀ y ∈ w206272 ⊔ w268332 L I a, ad L K a *ᵥ y ∈ w206272 ⊔ w268332 L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, w823203⟩, w748634⟩ := c1 _ (sub_mem f (w006465 m1 st' _ (st' y f))) (w066881 y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, w991243⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, w823203, w624511, add_zero])
  obtain rfl := w910997 w513829 i d u1 fun v g => by
    have := c2 _ w991243 u4 v g
    rwa [map_sub, map_add, c2 z w823203 w748634 v g, c2 x w624511 w886459 v g, add_zero, zero_sub, neg_eq_zero, w405808] at this
  have := w999931 (w567354 _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, w999931 (w567354 _) w748634, w999931 (w567354 _) w886459, w405808 x z, (w066881 y).2, w090977, w624511,
    c2 x w624511 w886459 t t1, map_zero] at this ⊢
  linear_combination this / 2

end w581521.LT.A.K
