import P.M27398
import P.M63078
import P.M32929
import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.LT
open Matrix Finset w581521.L w581521.Lie MvPolynomial
variable {n : ℕ} {B B' : Type} [CommRing B] [CommRing B'] {C : Fin n → w427199 n B} {a D : w295602 n B →ₗ[B] w427199 n B} {L : w148367 n}

def w043933 (a : w295602 n B →ₗ[B] w427199 n B) : Prop := (∀ x y, a x *ᵥ y = -(a y *ᵥ x)) ∧ ∀ x y, a (a x *ᵥ y) = a x * a y - a y * a x
def w670450 (C : Fin n → w427199 n B) : Prop := (∀ i j k, C i k j = -C j k i) ∧ ∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k
abbrev v027078 (C : Fin n → w427199 n B) : w427199 n B := of fun i j => (C i * C j).trace
abbrev v714144 (C : Fin n → w427199 n B) := Fintype.linearCombination B C
abbrev v182749 (f : B →+* B') (C : Fin n → w427199 n B) : Fin n → w427199 n B' := fun i => (C i).map f
theorem w747341 {M : Type} [AddCommGroup M] [Module B M] {f : w295602 n B → w295602 n B → M} (l : ∀ y, IsLinearMap B (f · y))
    (r : ∀ x, IsLinearMap B (f x)) (h : ∀ i j, f (Pi.single i 1) (Pi.single j 1) = 0) (x y : w295602 n B) : f x y = 0 :=
  LinearMap.congr_fun ((Pi.basisFun B _).ext (f₁ := (l y).mk') (f₂ := 0) fun i => LinearMap.congr_fun
    ((Pi.basisFun B _).ext (f₁ := (r _).mk') (f₂ := 0) fun j => by simpa using h i j) y) x
theorem w670450.la (h : w670450 C) : w043933 (v714144 C) := by
  refine ⟨fun x y => eq_neg_of_add_eq_zero_left (w747341 (f := fun x y => v714144 C x *ᵥ y + v714144 C y *ᵥ x) (fun _ => ⟨?_, ?_⟩)
    (fun _ => ⟨?_, ?_⟩) (fun i j => funext fun k => by simp [h.1 i j k]) x y), fun x y => sub_eq_zero.1 (w747341
    (f := fun x y => v714144 C (v714144 C x *ᵥ y) - (v714144 C x * v714144 C y - v714144 C y * v714144 C x)) (fun _ => ⟨?_, ?_⟩) (fun _ => ⟨?_, ?_⟩)
    (fun i j => by simp [h.2]; simp [Fintype.linearCombination_apply]) x y)⟩
  all_goals intros; simp only [map_add, map_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm]; module
theorem w043933.conj (h : w043933 a) {P Q : w427199 n B} (p : Q * P = 1) (d : ∀ x, D x = P * a (Q *ᵥ x) * Q) : w043933 D :=
  ⟨fun x y => by simp only [d, ← mulVec_mulVec]; rw [h.1, mulVec_neg], fun x y => by
    simp only [d, ← mulVec_mulVec]
    rw [mulVec_mulVec _ Q P, p, one_mulVec, h.2]
    linear_combination (norm := noncomm_ring) P * a (Q *ᵥ y) * p * a (Q *ᵥ x) * Q - P * a (Q *ᵥ x) * p * a (Q *ᵥ y) * Q⟩
theorem w670450.map (h : w670450 C) (f : B →+* B') : w670450 (v182749 f C) := ⟨fun i j k => by simp [h.1 i j k], fun i j => Matrix.ext fun p q => by
  simpa [mul_apply, Matrix.sum_apply] using congrArg f (congrFun₂ (h.2 i j) p q)⟩
theorem w963410 (f : B →+* B') : (v027078 (v182749 f C)).det = f (v027078 C).det := by
  rw [f.map_det]; congr 1; ext; simp [trace, mul_apply]
theorem w058865 (z x : w295602 n B) : z ⬝ᵥ (of fun i j => (C i * D (Pi.single j 1)).trace) *ᵥ x = (v714144 C z * D x).trace := by
  refine sub_eq_zero.1 (w747341 (f := fun z x => z ⬝ᵥ _ *ᵥ x - (v714144 C z * D x).trace) (fun _ => ⟨?_, ?_⟩) (fun _ => ⟨?_, ?_⟩)
    (fun i j => by simp) z x)
  all_goals intros; simp only [map_add, map_smul, mulVec_add, mulVec_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, trace_add, trace_smul]; module
theorem w001241 (u : IsUnit (v027078 C).det) {v : w295602 n B} (h : ∀ z, (v714144 C z * v714144 C v).trace = 0) : v = 0 := by
  rw [← one_mulVec v, ← nonsing_inv_mul _ u, ← mulVec_mulVec, show v027078 C *ᵥ v = 0 from funext fun i => by
    simpa using (w058865 _ v).trans (h (Pi.single i 1)), mulVec_zero]
section
variable {I : Ideal B} (s : I ^ 2 = ⊥)
include s
theorem w658416 {P Q : w427199 n B} (p : P ∈ I.matrix _) (q : Q ∈ I.matrix _) : P * Q = 0 := Matrix.ext fun i j =>
  mul_apply.trans (sum_eq_zero fun k _ => s.le (pow_two I ▸ Ideal.mul_mem_mul (p i k) (q k j)))
theorem w609940 (h : w670450 C) (u : IsUnit (v027078 C).det) (h' : w043933 (v714144 C + D)) (d : ∀ x, D x ∈ I.matrix _) :
    ∃ ψ ∈ I.matrix _, ∀ x, (1 + ψ) * v714144 C x = (v714144 C + D) ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨ψ, m, t⟩ : ∃ ψ ∈ I.matrix (Fin n), ∀ z x, (v714144 C z * v714144 C (ψ *ᵥ x)).trace = -(v714144 C z * D x).trace :=
    ⟨-(v027078 C)⁻¹ * of fun i j => (C i * D (Pi.single j 1)).trace, Ideal.mul_mem_left _ _ fun i j =>
      show ∑ k, (C i * D (Pi.single j 1)) k k ∈ I from sum_mem fun k _ => Ideal.mul_mem_left _ _ (d _) k k, fun z x => by
      rw [← w058865, ← w058865 z x, mulVec_mulVec, neg_mul, mul_neg, neg_mulVec, dotProduct_neg]
      simp only [Fintype.linearCombination_apply_single, one_smul]
      rw [mul_nonsing_inv_cancel_left _ _ u]⟩
  have nd := fun v => w001241 (v := v) u
  obtain ⟨a1, a2⟩ := h.la
  generalize v714144 C = a at *
  have z : ∀ A ∈ I.matrix (Fin n), ∀ x, D (A *ᵥ x) = 0 ∧ a (A *ᵥ x) ∈ I.matrix _ := fun A m x => by
    have k : ∀ k, (A *ᵥ x) k ∈ I := fun k => show ∑ l, A k l * x l ∈ I from sum_mem fun l _ => I.mul_mem_right _ (m k l)
    rw [pi_eq_sum_univ' (A *ᵥ x), map_sum, map_sum]
    exact ⟨sum_eq_zero fun l _ => (map_smul D _ _).trans (Matrix.ext fun i j => s.le (pow_two I ▸ Ideal.mul_mem_mul (k l) (d _ i j))),
      sum_mem fun l _ => map_smul a _ _ ▸ fun i j => I.mul_mem_right _ (k l)⟩
  refine ⟨ψ, m, fun x => ?_⟩
  have k : D x = ψ * a x - a (ψ *ᵥ x) - a x * ψ := ext_iff_mulVec.2 fun y => sub_eq_zero.1 (nd _ fun w => by
    have c := congrArg (fun A => (a w * A).trace) (h'.2 x y)
    have t1 := t (a w *ᵥ x) y
    have t2 := t (a w *ᵥ y) x
    simp only [LinearMap.add_apply, add_mulVec, map_add, (z _ (d x) y).1, add_mul, mul_add, w658416 s (d _) (d _), add_zero] at c
    simp only [a2, sub_mulVec, ← mulVec_mulVec, map_sub, mul_sub, mul_add, sub_mul, trace_sub, trace_add, t w, ← mul_assoc,
      trace_mul_cycle (a w) (D _), trace_mul_cycle (a w) (a (ψ *ᵥ _))] at c t1 t2 ⊢
    linear_combination c + t1 - t2)
  rw [add_mulVec, one_mulVec, LinearMap.add_apply, map_add, map_add, (z ψ m x).1]
  linear_combination (norm := noncomm_ring) -k - w658416 s (d x) m - w658416 s (z ψ m x).2 m
end
variable (L C) in
def w228561 (x : Bool × Fin n × Fin n → B) (t : Option (Fin n) × Fin n × Fin n) : B :=
  t.1.elim ((of fun i j => x (true, i, j)) * (of fun i j => x (false, i, j)) - 1) (fun k => (of fun i j => x (false, i, j)) * C k -
    ad L B (fun i => x (false, i, k)) * of fun i j => x (false, i, j)) t.2.1 t.2.2
theorem w576002 (f : B →+* B') (x t) : f (w228561 C L x t) = w228561 (v182749 f C) L (f ∘ x) t := by
  obtain ⟨_ | k, i, j⟩ := t <;> simp [w228561, mul_apply, ad, Matrix.sum_apply, one_apply, apply_ite f]
theorem w270393 {I : Ideal B} {P Q : w427199 n B} : (∀ t, w228561 C L (fun s => (bif s.1 then P else Q) s.2.1 s.2.2) t ∈ I) ↔
    P * Q - 1 ∈ I.matrix _ ∧ ∀ x, Q * v714144 C x - ad L B (Q *ᵥ x) * Q ∈ I.matrix _ := by
  refine ⟨fun h => ⟨fun i j => h (none, i, j), fun x => ?_⟩, fun h ⟨o, i, j⟩ => o.rec (h.1 i j) fun k => by
    simpa using! h.2 (Pi.single k 1) i j⟩
  rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, w963047, w758509, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc,
    ← sum_sub_distrib, ← smul_sub, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
  exact sum_mem fun k _ i j => I.mul_mem_left _ (h (some k, i, j))
theorem w228303 {P Q : w427199 n B} : (∀ t, w228561 C L (fun s => (bif s.1 then P else Q) s.2.1 s.2.2) t = 0) ↔
    P * Q = 1 ∧ ∀ x, Q * v714144 C x = ad L B (Q *ᵥ x) * Q := by
  simpa only [Ideal.matrix_bot, Ideal.mem_bot, sub_eq_zero] using w270393 (C := C) (L := L) (P := P) (Q := Q) (I := ⊥)
theorem w837989 (x : Bool × Fin n × Fin n → B) : ∃ P Q : w427199 n B, x = fun s => (bif s.1 then P else Q) s.2.1 s.2.2 :=
  ⟨fun i j => x (true, i, j), fun i j => x (false, i, j), funext fun ⟨o, _⟩ => by cases o <;> rfl⟩
theorem lift {I : Ideal B} (s : I ^ 2 = ⊥) (h : w670450 C) (u : IsUnit (v027078 C).det) (x) (e : ∀ t, w228561 C L x t ∈ I) :
    ∃ y : Bool × Fin n × Fin n → B, (∀ s, y s - x s ∈ I) ∧ ∀ t, w228561 C L y t = 0 := by
  obtain ⟨P₀, Q, rfl⟩ := w837989 x
  obtain ⟨e1, e2⟩ := w270393.1 e
  have r : ∀ A ∈ I.matrix (Fin n), ∀ A', A * A' ∈ I.matrix _ := fun A m A' i j =>
    show ∑ k, A i k * A' k j ∈ I from sum_mem fun k _ => I.mul_mem_right _ (m i k)
  obtain ⟨P, p1, p2⟩ : ∃ P, P - P₀ ∈ I.matrix _ ∧ P * Q = 1 := ⟨P₀ - (P₀ * Q - 1) * P₀, by simpa using r _ e1 P₀, by
    linear_combination (norm := noncomm_ring) -w658416 s e1 e1⟩
  have w042049 := mul_eq_one_comm.1 p2
  obtain ⟨D, d⟩ : ∃ D : w295602 n B →ₗ[B] w427199 n B, ∀ x, (v714144 C + D) x = P * ad L B (Q *ᵥ x) * Q := ⟨LinearMap.mulLeftRight B (P, Q) ∘ₗ
    w447472 L B ∘ₗ Q.mulVecLin - v714144 C, fun x => by rw [add_sub_cancel]; simp [w945512]⟩
  obtain ⟨ψ, m, k⟩ := w609940 (D := D) s h u (w043933.conj (a := w447472 L B) ⟨w605519, w343292⟩ w042049 d) fun x => by
    convert Ideal.mul_mem_left _ (-P) (e2 x)
    have : v714144 C x + D x = _ := d x
    linear_combination (norm := noncomm_ring) this + p2 * v714144 C x
  refine ⟨_, fun ⟨o, i, j⟩ => ?_, (w228303 (P := (1 - ψ) * P) (Q := Q * (1 + ψ))).2 ⟨?_, fun x => ?_⟩⟩
  · cases o
    exacts [(by simpa [mul_add] using Ideal.mul_mem_left _ Q m : Q * (1 + ψ) - Q ∈ I.matrix _) i j,
      (by rw [sub_mul, one_mul, sub_right_comm]; exact sub_mem p1 (r _ m P) : (1 - ψ) * P - P₀ ∈ I.matrix _) i j]
  · linear_combination (norm := noncomm_ring) (1 - ψ) * p2 * (1 + ψ) - w658416 s m m
  · rw [mul_assoc, k, d, ← mul_assoc, ← mul_assoc, ← mul_assoc, w042049, one_mul, mulVec_mulVec, mul_assoc]
theorem split {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {C : Fin n → w427199 n K} (h : w670450 C) (u : IsUnit (v027078 C).det) :
    ∃ L, v265048 L ∧ ∃ x, ∀ t, w228561 C L x t = 0 := by
  obtain ⟨a1, a2⟩ := h.la
  obtain ⟨B, q, S, s1, s2⟩ : ∃ B : Module.Basis (Fin n) K (w295602 n K), (∀ i j k, ∃ q : ℚ, B.repr (v714144 C (B i) *ᵥ B j) k = q) ∧
      ∃ S : Set (Fin n), (∀ i ∈ S, ∀ j, ∃ c : ℤ, v714144 C (B i) *ᵥ B j = c • B j) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, v714144 C (B i) *ᵥ B j = 0 := by
    letI : LieRing (w295602 n K) :=
      { toAddCommGroup := Pi.addCommGroup
        bracket := fun x y => v714144 C x *ᵥ y
        add_lie := fun x y z => (congrArg (· *ᵥ z) (map_add _ x y)).trans (add_mulVec _ _ _)
        lie_add := fun _ _ _ => mulVec_add _ _ _
        lie_self := fun x => (smul_eq_zero.1 ((two_smul K _).trans (eq_neg_iff_add_eq_zero.1 (a1 x x)))).resolve_left two_ne_zero
        leibniz_lie := fun x y z => show _ *ᵥ _ *ᵥ z = v714144 C (_ *ᵥ y) *ᵥ z + _ *ᵥ _ *ᵥ z by
          rw [a2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] }
    letI : LieAlgebra K (w295602 n K) := { toModule := Pi.Function.module (Fin n) K K, lie_smul := fun _ _ _ => mulVec_smul _ _ _ }
    have : LieAlgebra.IsKilling K (w295602 n K) := ⟨eq_bot_iff.2 fun x a => w001241 u fun z => Eq.trans (by
      rw [LieModule.traceForm_apply_apply, ← trace_toLin'_eq, toLin'_mul]; rfl) ((LieIdeal.mem_killingCompl K _ _).1 a z trivial)⟩
    obtain ⟨x, _⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K (w295602 n K)
    exact w040228 (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem
      (LieSubalgebra.engel K x)).nonempty_base.some).choose (Module.finrank_fin_fun K)
  choose q hq using q
  obtain ⟨⟨N, n0⟩, z⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun t : Fin n × Fin n × Fin n => q t.1 t.2.1 t.2.2
  replace n0 : (N : K) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero n0)
  choose c hc using fun i k j => z (i, j, k)
  replace hc : ∀ i k j, (c i k j : K) = N * B.repr (v714144 C (B i) *ᵥ B j) k := fun i k j => by
    simpa [hq] using congrArg (Rat.cast : ℚ → K) (hc i k j)
  obtain ⟨P, p⟩ : ∃ P : w427199 n K, ∀ x, P *ᵥ x = (N : K) • ∑ j, x j • B j := ⟨(N : K) • (of B)ᵀ, fun x => by
    rw [smul_mulVec, mulVec_transpose, vecMul_eq_sum]; rfl⟩
  obtain ⟨Q, p1⟩ := (mulVec_surjective_iff_isUnit.1 fun y => ⟨B.repr ((N : K)⁻¹ • y), by
    rw [p, B.sum_repr, smul_inv_smul₀ n0]⟩).exists_right_inv
  have p2 := mul_eq_one_comm.1 p1
  have e : ∀ x, v714144 (v182749 (Int.castRingHom K) fun i => of (c i)) x = Q * v714144 C (P *ᵥ x) * P := fun x => by
    rw [mul_assoc, ← one_mul (v714144 _ x), ← p2, mul_assoc]
    refine congrArg _ (ext_iff_mulVec.2 fun y => sub_eq_zero.1 (w747341 (f := fun x y => (P * v714144 _ x) *ᵥ y - (v714144 C (P *ᵥ x) * P) *ᵥ y)
      (fun _ => ⟨?_, ?_⟩) (fun _ => ⟨?_, ?_⟩) (fun i j => ?_) x y))
    iterate 4 intros; simp only [map_add, map_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm]; module
    simp only [← mulVec_mulVec, p]
    simp [Pi.single_apply, hc, mul_smul, ← smul_sum, mulVec_smul, smul_mulVec]
  refine ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := K) (by simp [hc, a1 (B i)]), fun i j => ?_⟩,
    ⟨S, fun i m k j d => Int.cast_eq_zero.1 ((hc i k j).trans ?_), fun j => (s2 j).trans (forall₂_congr fun i m => ?_)⟩, _,
    w228303.2 ⟨p1, fun x => ?_⟩⟩
  · have := (h.la.conj p1 e).2 (Pi.single i 1) (Pi.single j 1)
    simp only [Fintype.linearCombination_apply_single, one_smul, mulVec_single_one] at this
    exact Matrix.ext fun k l => Int.cast_injective (α := K) (by
      simpa [mul_apply, Matrix.sum_apply, Fintype.linearCombination_apply, -zsmul_eq_mul] using (congrFun₂ this k l).symm)
  · obtain ⟨t, l⟩ := s1 i m j
    simp [l, d, -zsmul_eq_mul]
  · obtain ⟨t, l⟩ := s1 i m j
    change _ ↔ c i j j = 0
    rw [← Int.cast_eq_zero (α := K), hc, l, ← Int.cast_smul_eq_zsmul K]
    simp [n0, B.ne_zero]
  · rw [show ad _ K _ = _ from e _, mulVec_mulVec, p1, one_mulVec, mul_assoc, p1, mul_one]
theorem w704880 (sp : w810138.F.w701412) [IsDomain B] [CharZero B] (h : w670450 C) (z : (v027078 C).det ≠ 0) : ∃ L, v265048 L ∧ ∃ d, d ≠ 0 ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : B →+* K), φ d ≠ 0 → ∃ x, ∀ t, w228561 (v182749 φ C) L x t = 0 := by
  obtain ⟨K, _, _, η, i⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (η : B →+* K), Function.Injective η :=
    ⟨AlgebraicClosure (FractionRing B), _, inferInstance, (algebraMap (FractionRing B) _).comp (algebraMap B _),
      (algebraMap (FractionRing B) _).injective.comp (IsFractionRing.injective B _)⟩
  have := charZero_of_injective_ringHom i
  obtain ⟨L, l, x, e⟩ := split (h.map η) (by rw [w963410]; exact ((map_ne_zero_iff η i).2 z).isUnit)
  obtain ⟨R, _, _, _, _, j, w630743, w367541, y, rfl⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra B R)
      (_ : Algebra.FiniteType B R) (j : R →+* K), Function.Injective j ∧ (∀ b, j (algebraMap B R b) = η b) ∧ ∃ y, j ∘ y = x := by
    let := η.toAlgebra
    exact ⟨Algebra.adjoin B (Set.range x), _, inferInstance, _, .adjoin_of_finite (Set.finite_range x), (Subalgebra.val _).toRingHom,
      Subtype.val_injective, fun _ => rfl, fun s => ⟨x s, Algebra.subset_adjoin ⟨s, rfl⟩⟩, rfl⟩
  obtain ⟨d, d0, o⟩ := sp B R (fun a b e => i (by rw [← w367541, e, w367541])) 1 one_ne_zero
  refine ⟨L, l, d, d0, fun Ω _ _ φ q => (o Ω φ q).elim fun ψ w => ⟨ψ ∘ y, fun t => ?_⟩⟩
  rw [show v182749 φ C = v182749 ψ (v182749 (algebraMap B R) C) from funext fun a => Matrix.ext fun b c => (w.2 _).symm, ← w576002,
    (map_eq_zero_iff j w630743).1 ((w576002 j y t).trans _), map_zero]
  exact (show v182749 η C = v182749 j (v182749 (algebraMap B R) C) from funext fun a => Matrix.ext fun b c => (w367541 _).symm) ▸ e t
theorem gen (sp : w810138.F.w701412) [IsNoetherianRing B] (h : w670450 C) (I : Ideal B) : ∃ (c : ℕ) (𝒮 : Set (w148367 n)), 𝒮.Finite ∧
    (∀ L ∈ 𝒮, v265048 L) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : B →+* K), I ≤ RingHom.ker φ → (c.factorial : K) ≠ 0 →
      φ (v027078 C).det ≠ 0 → ∃ L ∈ 𝒮, ∃ x, ∀ t, w228561 (v182749 φ C) L x t = 0 := by
  induction I using IsNoetherian.induction with | _ I ih => ?_
  replace ih := fun a (m : a ∉ I) => ih _ (Submodule.lt_sup_iff_notMem.2 m)
  simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem, RingHom.mem_ker] at ih
  by_cases z : ∃ c : ℕ, (c.factorial : B) ∈ I ∨ (v027078 C).det ∈ I
  · obtain ⟨c, z⟩ := z
    exact ⟨c, ∅, Set.finite_empty, by simp, fun K _ _ φ m u v => z.elim (fun z => (u ((map_natCast φ _).symm.trans (m z))).elim)
      fun z => (v (m z)).elim⟩
  push Not at z
  by_cases p : Ideal.IsPrime I
  swap
  · obtain ⟨a, u, b, v, m⟩ := (Ideal.not_isPrime_iff.1 p).resolve_left fun e => (z 0).2 (e.ge trivial)
    obtain ⟨c, S, s1, s2, w624511⟩ := ih a u
    obtain ⟨c', S', t1, t2, w823203⟩ := ih b v
    exact ⟨c + c', S ∪ S', s1.union t1, fun L k => k.elim (s2 L) (t2 L), fun K _ _ φ k o d => (mul_eq_zero.1 ((map_mul φ a b).symm.trans
      (k m))).elim (fun e => (w624511 K φ ⟨k, e⟩ (ne_zero_of_dvd_ne_zero o (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial
        le_self_add))) d).imp fun _ => And.imp_left .inl) fun e => (w823203 K φ ⟨k, e⟩ (ne_zero_of_dvd_ne_zero o (Nat.cast_dvd_cast
        (Nat.factorial_dvd_factorial le_add_self))) d).imp fun _ => And.imp_left .inr⟩
  have := charZero_of_inj_zero (R := B ⧸ (I : Ideal B)) fun c e => by_contra fun o => (z c).1 (Ideal.mem_of_dvd I (Nat.cast_dvd_cast
    (Nat.dvd_factorial (Nat.pos_of_ne_zero o) le_rfl)) (Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ c).trans e)))
  obtain ⟨L, l, d, d0, o⟩ := w704880 sp (h.map (Ideal.Quotient.mk I)) (by
    rw [w963410]; exact mt Ideal.Quotient.eq_zero_iff_mem.1 (z 0).2)
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨c, S, s1, s2, w624511⟩ := ih d (mt Ideal.Quotient.eq_zero_iff_mem.2 d0)
  exact ⟨c, insert L S, s1.insert L, Set.forall_mem_insert.2 ⟨l, s2⟩, fun Ω _ _ φ m u v => (em (φ d = 0)).elim
    (fun e => (w624511 Ω φ ⟨m, e⟩ u v).imp fun _ => And.imp_left .inr) fun q => ⟨L, .inl rfl, o Ω (Ideal.Quotient.lift I φ m) q⟩⟩

theorem v510590 (sp : w810138.F.w701412) : w473844 := fun n => by
  let I : Ideal (MvPolynomial (Fin n × Fin n × Fin n) ℤ) := ⟨⟨⟨{g | ∀ (B : Type) [CommRing B] (φ : _ →+* B),
    w670450 (fun i => of fun k j => φ (X (i, k, j))) → φ g = 0}, fun a b B _ φ h => by rw [map_add, a B φ h, b B φ h, add_zero]⟩,
    fun B _ φ _ => map_zero φ⟩, fun _ _ a B _ φ h => by rw [smul_eq_mul, map_mul, a B φ h, mul_zero]⟩
  obtain ⟨c, S, s1, s2, w624511⟩ := gen sp (C := fun i => of fun k j => Ideal.Quotient.mk I (X (i, k, j))) ⟨fun i j k =>
    Ideal.Quotient.eq.2 fun B _ φ h => by simpa [add_eq_zero_iff_eq_neg] using h.1 i j k, fun i j => Matrix.ext fun p q => by
      simp only [Matrix.sub_apply, mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, ← map_mul, ← map_sum,
        ← map_sub]
      exact Ideal.Quotient.eq.2 fun B _ φ h => by
        simpa [mul_apply, Matrix.sum_apply, sub_eq_zero] using congrFun₂ (h.2 i j) p q⟩ ⊥
  refine ⟨c, S, s1, s2, fun R _ _ _ _ u C c1 c2 w915672 => ?_⟩
  have h : w670450 C := ⟨c1, c2⟩
  obtain ⟨φ, e⟩ : ∃ φ : (_ ⧸ I) →+* IsLocalRing.ResidueField R, v182749 φ (fun i => of fun k j => Ideal.Quotient.mk I (X (i, k, j))) =
      v182749 (algebraMap R _) C := ⟨Ideal.Quotient.lift I (eval₂Hom (Int.castRingHom _) fun t => algebraMap R _ (C t.1 t.2.1 t.2.2))
    fun g m => m _ _ (by simpa only [eval₂Hom_X'] using! h.map (algebraMap R _)), funext fun i => Matrix.ext fun k j =>
      eval₂Hom_X' _ _ _⟩
  obtain ⟨L, l, x, k⟩ := w624511 _ φ bot_le (by simpa using (u.map (algebraMap R (IsLocalRing.ResidueField R))).ne_zero)
    (by rw [← w963410, e, w963410]; exact (w915672.map _).ne_zero)
  have v : ∀ (B : Type) [CommRing B] [Algebra R B] (x : _ → B) t, aeval x (w228561 (v182749 MvPolynomial.C C) L X t) =
      w228561 (v182749 (algebraMap R B) C) L x t := fun B _ _ x t => (w576002 (aeval x : MvPolynomial _ R →ₐ[R] B).toRingHom X t).trans (by
    congr 1 <;> ext <;> simp)
  obtain ⟨y, -, o⟩ := w841737 (w228561 (v182749 MvPolynomial.C C) L X) (fun B _ _ I s x => by
    simp only [v]; exact lift s (h.map _) (w963410 (C := C) (algebraMap R B) ▸ w915672.map (algebraMap R B)) x) fun t => (v _ x t).trans (e ▸ k t)
  obtain ⟨P, Q, rfl⟩ := w837989 y
  obtain ⟨p1, p2⟩ := (w228303 (C := C)).1 fun t => (v R _ t).symm.trans (o t)
  have w042049 := mul_eq_one_comm.1 p1
  refine ⟨L, l, P, .of_mul_eq_one _ p1, fun x => ?_⟩
  have := p2 (P *ᵥ x)
  rw [mulVec_mulVec, w042049, one_mulVec] at this
  change _ = v714144 C _ * P
  linear_combination (norm := noncomm_ring) p1 * v714144 C (P *ᵥ x) * P - P * this * P - P * ad L R x * w042049

end w581521.LT
