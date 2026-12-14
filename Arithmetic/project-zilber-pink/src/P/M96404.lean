import P.M26917
import P.M17573
import P.M98012
import P.M13170

set_option autoImplicit false
noncomputable section
namespace w581521.E.w590302
open Matrix Filter Topology IsUltrametricDist w581521.L
open w692049 (w277309 w962158 Eqv)
open scoped Nat
variable {n : ℕ} {L : w148367 n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem w777373 {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, w544947⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, w333658, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (w544947 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem v675756 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) (h : w295602 n K) : ∃ a : w295602 n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.w797567 L K; letI := LT.la L K; haveI := LT.w881889 L K w513829
  obtain ⟨a, s, k⟩ := w777373 (K := K) h
  have e : ∀ x, LieAlgebra.ad K (w295602 n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : w427199 n K}
abbrev w654877 (A : w427199 n K) (k : ℤ) : Submodule K (w295602 n K) := Module.End.eigenspace (mulVecLin A) k
theorem w428981 (A : w427199 n K) (ψ : ℤ → K) : ∃ s : w427199 n K, ∀ k, ∀ w ∈ w654877 A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (w295602 n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem w582071 (h : ⨆ k, w654877 A k = ⊤) {B C : w427199 n K} (e : ∀ k, ∀ w ∈ w654877 A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem w719129 {k : ℤ} {w : w295602 n K} : w ∈ w654877 A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem w026410 {h : w295602 n K} (t : ⨆ k, w654877 (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : w427199 n K, w954675 L s ∧
    ∀ k, ∀ w ∈ w654877 (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := w428981 (ad L K h) (u ^ ·)
  refine ⟨s, fun x => w582071 t fun j z w646542 => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, w605519 x, w605519 (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine w582071 t fun i x w382937 => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ w646542, hs _ _ w382937, hs (j + i), w758509, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [w719129, v511422, w719129.1 w646542, w719129.1 w382937, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem w450790 (t : ⨆ k, w654877 A k = ⊤) (k : ℕ) {b : w295602 n K} (e : A ^ k *ᵥ b = 0) : b ∈ w654877 A 0 := by
  obtain ⟨r, hr⟩ := w428981 A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := w582071 t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w719129.1 m, mulVec_smul, w719129.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [w719129, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem w927746 (w702372 : 0 < l) {j : ℕ} {α : w427199 n ℚ} {A : w427199 n ℤ} (e : w277309 A = (l : ℚ) ^ j • α) : w231743 (w447730 l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem w933283 (w702372 : 0 < l) {D : w063846} {M : ℕ} {α : w427199 D.n ℚ} : α ∈ w265173 D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ w231743 (w447730 l) α ∧ w231743 (w447730 l) α' ∧ w231743 (w447730 l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨w894199 w702372 i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • w277309 C, mul_nonsing_inv α d.isUnit, w927746 w702372 a, w927746 w702372 b, w927746 w702372 (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (w373337 b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem w573008 (w702372 : 0 < l) {D : w063846} {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w277309 γ.1 ∈ w265173 D l M := by
  obtain ⟨a, c⟩ := ((w229411 D M).1 γ).1 h
  choose B hB using c
  refine (w933283 w702372).2 ⟨((w229411 D M).2 γ a).2.2, _, v930430 ℚ (of B), (w619373 γ).1, w231743.int _, w231743.int _, w231743.int _, ?_⟩
  have := congrArg (v930430 ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : w427199 D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, w669053, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem w912113 {D : w063846} {M M' : ℕ} (h : M ∣ M') : D.w499190 M' ≤ D.w499190 M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem w907363 (w236842 : w240050.w980100.w912355) {D : w063846} (h : w102596 D) {M : ℕ} (M0 : 0 < M) (w654583 : 3 ∣ M) (x : w295602 D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.w499190 M, A = w277309 γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := w236842 D M M0 w654583
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← w538570 U, w802905]
  intro a w845128
  rw [h a (w240050.w980100.w629629 fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ w398963 U := (s.ge hy).2
  rw [w198395]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [w729349, w825663, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((w802905 U a).1 w845128 z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def v482476 (D : w063846) (M : ℕ) : Submonoid (w427199 D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ w265173 D l M, g = v083616 ℚ_[l] α}
  one_mem' := ⟨_, w573008 (Fact.out : l.Prime).pos (one_mem _), ((w541783.w877267 1).trans w533388).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have w702372 := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, w560602, w531508⟩ := (w933283 w702372).1 m
    obtain ⟨w277002, β', B, w747348, w583709, w462446, w810668, w623347⟩ := (w933283 w702372).1 m'
    refine ⟨α * β, (w933283 w702372).2 ⟨⟨w954675.mul a0.1 w277002.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul w583709, w462446.mul a3,
      fun i j => add_mem (w560602 i j) (a2.mul w810668 i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show v083616 ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (w277002.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, w747348, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← w531508, w623347, mul_add, mul_one, mul_smul_comm]

theorem w833109 {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem w760162 {A v v' : w427199 n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [w833109 i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w833109 i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem w110666 (w236842 : w240050.w980100.w912355) (w293067 : w810138.w883958) (w079641 : w810138.v972529) : w416950 := by
  have tau := w232697 w293067 w079641
  intro D l _ M Z w597550 M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (w427199 D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ w265173 D l M, w625294 ε (v734540 α) g) ∧
      ∀ α ∈ w265173 D l M, v734540 α ∈ C :=
    ⟨(v482476 l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (w015743 e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (w015743 e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, w611040, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, w382577⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, w954675 D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := w541783.w955998 D l (D.w499190 (3 * M)) (w912113 (dvd_mul_right 3 M))
      (w907363 w236842 w597550 (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := w244725 (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((w015743 e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, w573008 p0 (w912113 (dvd_mul_left M 3) m), d'⟩
  have w563869 : ∀ g, Lie.v298013 D.L g → w625294 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (w015743 e).2 d
    obtain ⟨g', i, -, n'⟩ := w244725 (d.trans_le e1)
    refine ⟨w382577 g a.2 d, g', w382577 g' (w954675.v308409 a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (w962180 n' _).trans_lt d
  obtain ⟨h, t, w512847, -⟩ := w562367 D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.w059037, w758509, smul_mulVec, mulVec_smul, w567354, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [w758509]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := v675756 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := w026410 t (w702372 (l := l))
  obtain ⟨s', w043480, hs'⟩ := w026410 t (inv_ne_zero (w702372 (l := l)))
  have i : s * s' = 1 := w582071 t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ w702372, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have w857491 : ∀ (s s' : w427199 D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → w954675 D.L s → (∀ k, ∀ w ∈ w654877 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, w271445, -, w691979, w661122, w269440, w080424, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (w450790 t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', w998745, w136914⟩ := w563869 v w691979 w269440
    obtain ⟨-, w', w429097, w507647⟩ := w563869 w w661122 w080424
    refine ⟨j, w271445, ?_⟩
    have := C.mul_mem w998745 (C.mul_mem (C.mul_mem (C0 τ m) mv) w429097)
    rwa [e1, mul_assoc _ w, w507647, mul_one, ← mul_assoc, mul_eq_one_comm.1 w136914, one_mul] at this
  obtain ⟨j, w271445, w353001⟩ := w857491 s s' _ i as hs
  obtain ⟨j', w001667, w313617⟩ := w857491 s' s _ i' w043480 hs'
  let V : Submodule ℚ_[l] (w295602 D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have w317680 : Z ∈ V := (w512847.trans (iSup₂_le fun k w450000 w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ w575353 v385814 w450000)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have w456038 := Metric.tendsto_nhds.1 (w071757 (w447472 D.L ℚ_[l]) 0 0).1 ε e
  have w475049 := Metric.tendsto_nhds.1 ((w447472 D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (w575353 (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually w317680 (w456038.and w475049))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos w271445 w001667))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := w382577 _ (w232733 (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have w919495 := pow_mul_pow_eq_one (j * j' * N) i
  rw [(w011938 as _).w819044 w919495, w760162 nil w919495] at m1
  have w066881 := C.pow_mem w353001 (j' * N)
  have w894543 := C.pow_mem w313617 (j * N)
  rw [← pow_mul, ← mul_assoc] at w066881 w894543
  rw [mul_comm j'] at w894543
  have := C.mul_mem w894543 (C.mul_mem m1 w066881)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 w919495, mul_one, ← mul_assoc, mul_eq_one_comm.1 w919495, one_mul] at this

end w581521.E.w590302
