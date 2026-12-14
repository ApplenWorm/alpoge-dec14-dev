import P.M57956
import P.M28022
import P.M85870
import P.M86707
import P.M09995

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem w592725 : w184138 := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, w299695.w938564 hR (by repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), fun E J W X w455305 hE w513829 r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := w536533 w455305 r st
  obtain ⟨f1, f2⟩ := w455305.v489398
  have fix : ∀ x ∈ W, w343542 P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (w455305.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, v407895 E x y = x ⬝ᵥ w343542 (w277309 E) *ᵥ y := fun x y => by
    rw [v407895]
    congr 2
  have sk : (w343542 (w277309 E))ᵀ = -w343542 (w277309 E) := (congrArg (fun x => w343542 (w277309 x)) w455305.w313531).trans (map_neg (w735801.comp w129769) E)
  have sq : w343542 (w277309 E) * w343542 (w277309 E) = -1 := by
    rw [← w932100, ← w418333, hE.1]
    exact (map_neg (w735801.comp w129769) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |w343542 (w277309 E) i j| ≤ 1 := fun i j => by
    simp only [w343542, w277309, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * w343542 P = w343542 P * J ∧ ∀ i j, |w343542 P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize w343542 (w277309 E) = e at *
  generalize w343542 P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have w560602 : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], w560602, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have w531508 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← w560602, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [w531508, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, w531508, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := w895152 (w895152 w513829 b) (w050059 s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (w895152 b w513829 l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, w455305.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have w214124 := (abs_nonneg _).trans (w513829 i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (w372148 (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem w461227 (P : w938617) (w531433 : w799655) : w039817 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, w747348, P⟩ := P (ι × ι) _ (hR.E 1) (w299695.w955569 hR hκ)
  rw [w299695.w579519] at w747348
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, w299695.v791119 (k := 3) hR (by have := w299695.up (k := 3) w747348; have := w299695.w718892 3 hκ; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), ?_⟩
  clear w747348 hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE w214124 w513829 env w314287 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w512593 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, w638097⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => w427383 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (w531433 ι E J θ).2.2.2.1 T
    have ne : w427383 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (w427383 (2 • 1)) W T' ((w531433 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨w427383 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N w314287 => by
        obtain ⟨u, w144888, hu⟩ := G σ hσ N w314287
        refine ⟨_, (w531433 ι E J θ).2.2.2.2.2 N σ u w144888, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((w049976 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * w277309 E * w277309 a).trace = z) →
        Dual (w236842 E) (𝒪.map φ) (w427383 (w343542 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = w427383 (2 • a) from rfl, w885636, w666244 w531433, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.w455305.pos (w011396 (w427383 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((w427383 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := w932860 w531433 hE w513829
      have w570428 := w372148 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize w142498 (w236842 E) (w236842 J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right w570428 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 w214124, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) w512593, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((w638097 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((w638097 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [w666244 w531433] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem w728653 (w531433 : w799655) (r1 : w588463) : w938378 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, w747348, e1⟩ := w592725 (ι × ι) _ (hR.E 1) (w299695.w955569 hR hκ)
  rw [w299695.w579519] at w747348
  refine ⟨c, w299695.up w747348, fun E J X C w455305 hE w214124 w513829 env => ?_⟩
  obtain ⟨W, ⟨⟨w247127, w187560, -⟩, -⟩, w638097⟩ := env.least
  obtain ⟨P, p1, p2, w042049, w182631, w682313⟩ := e1 _ _ W X ((w531433 ι E J 0).2.1 w455305) ((w531433 ι E J 0).2.2.1 hE) (fun p q => by
    rw [w236842, blockDiagonal_apply]
    split_ifs
    exacts [w513829 _ _, abs_zero.trans_le w214124]) w247127 w187560
  obtain ⟨e, Q, e0, hQ⟩ := w542386 P
  have fix : ∀ x ∈ C, v644959 P x = x := fun x hx => w148765 (Matrix.ext fun i j =>
    congrFun ((w370555 P x).trans (p2 _ ((w638097 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • v644959 P (w277309 z) = w277309 (v644959 Q z) := fun z => by rw [w637513, ← hQ, w084188]
  refine ⟨v644959 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((w638097 _).1 (w370555 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := w042049 (w427383 (w343542 x)) (w427383 (w343542 y))
    rw [← w370555, ← w370555, w666244 w531433, w666244 w531433] at this
    exact_mod_cast this
  · convert w682313 (a, b) (i, j)
    simp [v644959, w427383, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : w236842 J * w343542 (w277309 Q) = w343542 (w277309 Q) * w236842 J := by
      have : w343542 (w277309 Q) = (e : ℝ) • w343542 P := by
        rw [← hQ]
        ext p q
        simp [w343542]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show w236842 J * w343542 P = _ from w182631]
    have w087246 : v644959 Q 1 = (e : ℤ) • 1 := w096662 (by rw [← int, w693582, w086039, fix 1 C.one_mem, Int.cast_natCast])
    have w269440 : ∀ i j, (e : ℤ) * N ∣ (v644959 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * w283160 Q j l) i l := by
        rw [show (e : ℤ) • u = u * v644959 Q 1 by rw [w087246, Matrix.mul_smul, mul_one], mul_apply]
        simp only [w789558, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, w789558, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (w283160 Q j l) (w358459 c1 j l) i l)
    choose m hm using w269440
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← w693582]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem w484937 (c0 : v458626) (w617143 : w632926) (w020316 : w849656) (w900349 : w299695.w595886) (e2 : v297605) (w694113 : w039817) (w033666 : w938378) : w218829 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, w704652, w617143⟩ := w617143 ι R₀ hR hκ
  obtain ⟨a2, w113818, w020316⟩ := w020316 ι R₀ hR hκ
  obtain ⟨c, w564077, w900349⟩ := w900349 ι R₀ hR hκ
  obtain ⟨a3, w553221, w694113⟩ := w694113 ι R₀ hR hκ
  obtain ⟨w560602, w995117, w033666⟩ := w033666 ι R₀ hR hκ
  refine ⟨(a3 + w560602 + 2) * a2 + (c.factorial + (a3 + (a3 + w560602 + 2) * a1)) * c, w299695.v791119 (k := 4) hR (by have := w299695.up (k := 4) w564077; have := w299695.up (k := 4) w704652; have := w299695.up (k := 4) w113818; have := w299695.up (k := 4) w995117; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), ?_⟩
  clear w564077 w704652 w113818 w553221 w995117 hκ hR
  intro E J θ k _ η X 𝔫 q T D hE w214124 w513829 pf mt w807418 G
  obtain ⟨C, env⟩ := e2 ι E J T.w455305
  obtain ⟨pr, e, e0, m1, w066881, w894543, w258653, w743280, w399601⟩ := w033666 E J X C T.w455305 hE w214124 w513829 env
  have q0 := w807418.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    w264209 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ w404323 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := w694113 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE w214124 w513829 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N w314287 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, w144888, u1, w780697⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.w455305.w317477 w144888).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N w314287).1 _ p w144888, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (w573381 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 w573381
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => w904567 (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := w780697 y hy
        exact ⟨z, hz, w904567 h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear w694113 w033666 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • w277309 l))ᵀ * w277309 E * w277309 a).trace = z := fun l r w039537 hl => w874503 fun a ha => by
    have w575353 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos w039537 q0).ne'
    have w280342 : (r : ℤ) ∣ q := by exact_mod_cast w039537
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (w277309 a) = w277309 b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := w399601 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((w280342.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := w743280 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, w693582, w693582, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact w280342.mul_right _
    refine ⟨z, ?_⟩
    rw [w894543, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (w277309 l)ᵀ = w277309 lᵀ from rfl,
      ← w418333, ← w418333, w887630, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (w277309 x * pr (w277309 y)).trace = r * z := fun x r w039537 hx y => by
    have w575353 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos w039537 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r w039537 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [w894543, w066881 _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (w277309 (-(x * E))ᵀ)ᵀ = w277309 (-(x * E))ᵀᵀ from rfl, ← w418333, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w512593 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have w043532 : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 w043532 hδ ⊢
  have w782478 := w069828 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + w560602)) δ0 m1 w066881 (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((w258653 i j a b).trans (pow_le_pow_left₀ (by linarith) w043532 _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [w240466, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have w864074 : ∀ n, (p ^ (a3 + w560602) + 2) ^ n ≤ p ^ ((a3 + w560602 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + w560602) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, w849597, hN⟩ := (w617143 _ _ (by positivity) w782478).2 env.nd
  have w314287 := w849597.1
  refine ⟨(w020316 _ (by positivity)).1 _ _ ((w864074 a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, w894199 (U := 𝔫.toSubmodule) w807418 (by positivity)
      (w900349 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r w039537 x hx h i j => ?_), ?_⟩
  · rw [env.w481399]
    exact ((w020316 _ (by positivity)).2.2 _ ⊥ w782478 fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := w849597.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r w039537 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, w240466, trace_single_mul, sub_eq_zero] at this
    rw [w066881 _ hB, trace_mul_comm, ← this] at hz
    simp only [w277309, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (w372148 p2 _) (mul_le_mul hδ (hN.trans (w864074 a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end w230523
