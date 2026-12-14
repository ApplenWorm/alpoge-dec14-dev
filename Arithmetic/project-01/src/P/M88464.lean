import P.M32806

set_option autoImplicit false
noncomputable section
namespace w803620.w110002
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter Module
open Fintype (card)
open w848704 (w687479)
theorem v157470 (b d : ℕ) : (b + 1) ^ d ≤ (d * b + d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e := Nat.add_one_mul_choose_eq ((d + 1) * b + d) d
    have l : (d * b + d).choose d ≤ ((d + 1) * b + d).choose d := Nat.choose_le_choose d (by nlinarith)
    refine Nat.le_of_mul_le_mul_right (c := d + 1) ?_ d.succ_pos
    rw [← add_assoc, ← e]
    calc (b + 1) ^ (d + 1) * (d + 1) = ((d + 1) * b + d + 1) * (b + 1) ^ d := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih.trans l)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K]
theorem w570544 {U U' : Set K} {N : ℕ} (h : Box k F U N) (l : U ⊆ U') : Box k F U' N := by
  obtain ⟨σ, a, b, t, D, τ, ω, γ, p, q, s, ⟨n, u, c, r, e⟩, w⟩ := h
  exact ⟨σ, a, b, t, D, τ, ω, γ, p, q, s, ⟨n, u, c, r.trans l, e⟩, w⟩
theorem w219949 {U : Set K} {N : ℕ} (h : Box k F U N) : v021549 k F := by
  obtain ⟨σ, a, b, t, D, τ, ω, γ, p, -⟩ := h
  exact p.fg
theorem drop (g : v775441 F K) (E : IntermediateField F K) (h : E ≠ ⊥) {d : ℕ} (e : Algebra.trdeg F K = d) :
    ∃ d' < d, Algebra.trdeg E K = (d' : ℕ) := by
  have a := trdeg_add_eq F E (A := K)
  rw [e] at a
  obtain ⟨⟨p, hp⟩, q, hq⟩ := (Cardinal.add_lt_aleph0_iff.1 (Cardinal.lt_aleph0.2 ⟨d, a⟩)).imp Cardinal.lt_aleph0.1 Cardinal.lt_aleph0.1
  refine ⟨q, ?_, hq⟩
  have : p ≠ 0 := by
    rintro rfl
    have : Algebra.IsAlgebraic F E := trdeg_eq_zero_iff.1 (by simpa using hp)
    exact h (eq_bot_iff.2 fun x hx => g x (IntermediateField.isAlgebraic_iff.1 (this.isAlgebraic ⟨x, hx⟩)))
  rw [hp, hq] at a
  have : p + q = d := by exact_mod_cast a
  omega
theorem v459462 {ι : Type} (s : Finset ι) (W : Submodule F K) (f : ι → K) (h : ∀ i, f i ∈ W) : ∏ i ∈ s, f i ∈ W ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.card_cons, _root_.pow_succ']
    exact Submodule.mul_mem_mul (h i) ih
theorem w361913 {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → K) (W V : Submodule F K) (fg : V.FG) (a : ℕ) (c : K) (c0 : c ≠ 0) (hc : c ∈ W) (hx : ∀ i, c * x i ∈ W)
    (l : W ^ (card ι * a) ≤ V) : (a + 1) ^ card ι ≤ finrank F V ∨ ∃ P ≠ (0 : MvPolynomial ι F), P.totalDegree ≤ card ι * a ∧ MvPolynomial.aeval x P = 0 := by
  have h : ∀ γ : ι → Fin (a + 1), (c ^ a) ^ card ι * ∏ i, x i ^ (γ i : ℕ) ∈ V := fun γ => l <| by
    have := v459462 Finset.univ (W ^ a) (fun i => c ^ a * x i ^ (γ i : ℕ)) fun i => by
      have e : a - γ i + γ i = a := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (γ i).2)
      have := Submodule.mul_mem_mul (Submodule.pow_mem_pow W hc (a - γ i)) (Submodule.pow_mem_pow W (hx i) (γ i))
      rwa [← _root_.pow_add, mul_pow, ← mul_assoc, ← _root_.pow_add, e] at this
    rwa [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul W, mul_comm a] at this
  by_cases li : LinearIndependent F fun γ => (⟨_, h γ⟩ : V)
  · have := Module.Finite.iff_fg.2 fg
    exact .inl (by simpa using li.fintype_card_le_finrank)
  obtain ⟨g, e, γ₀, w586492⟩ := Fintype.not_linearIndependent_iff.1 li
  let ν : (ι → Fin (a + 1)) → ι →₀ ℕ := fun γ => Finsupp.equivFunOnFinite.symm fun i => γ i
  have inj : Function.Injective ν := fun γ γ' p => funext fun i => Fin.ext (by simpa [ν] using DFunLike.congr_fun p i)
  refine .inr ⟨∑ γ, MvPolynomial.monomial (ν γ) (g γ), fun p => w586492 ?_, MvPolynomial.totalDegree_finsetSum_le fun γ _ => ?_, ?_⟩
  · simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, inj.eq_iff] using congrArg (fun P : MvPolynomial ι F => P.coeff (ν γ₀)) p
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ν γ i) a fun i _ => Nat.lt_succ_iff.1 (γ i).2
  · refine mul_left_cancel₀ (pow_ne_zero (card ι) (pow_ne_zero a c0)) ?_
    have e' := congrArg V.subtype e
    rw [map_sum, map_zero] at e'
    rw [mul_zero, map_sum, Finset.mul_sum, ← e']
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_smul, Algebra.smul_def, mul_left_comm]
    rfl
variable [Algebra k K]
theorem w390438 [IsScalarTower k F K] {U U' : Set K} (h : w194778 k U) (l : U ⊆ U') : w194778 F U' := by
  have : (⊤ : IntermediateField k K) ≤ (adjoin F {a | ∃ g ∈ U', ∃ g' ∈ U', a = g / g'}).restrictScalars k :=
    (Eq.ge h).trans (adjoin_le_iff.2 fun a ⟨g, p, g', q, e⟩ => subset_adjoin F _ ⟨g, l p, g', l q, e⟩)
  exact eq_top_iff.2 fun x _ => this IntermediateField.mem_top
theorem v418731 [CharZero k] [IsScalarTower k F K] [FiniteDimensional F K] (V : Submodule k K) (h : span F (V : Set K) = ⊤) :
    ∃ r ∈ V, ∃ s ∈ V, s ≠ 0 ∧ adjoin F {r / s} = ⊤ := by
  have := w684624 k F
  obtain ⟨s, hs, s0⟩ : ∃ s ∈ V, s ≠ 0 := by
    by_contra! p
    exact bot_ne_top ((span_eq_bot.2 p).symm.trans h)
  have : Finite (IntermediateField F K) := Field.finite_intermediateField_of_exists_primitive_element F K (Field.exists_primitive_element F K)
  let Q : IntermediateField F K → Submodule F K := fun E => (Subalgebra.toSubmodule E.toSubalgebra).comap (LinearMap.mulRight F s⁻¹)
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun E : {E : IntermediateField F K // E ≠ ⊤} => ((Q E.1).restrictScalars k).comap V.subtype) fun E p => E.2 <| eq_top_iff.2 fun x _ => by
      have a : span F (V : Set K) ≤ Q E.1 := span_le.2 fun y hy => (eq_top_iff.1 p (Submodule.mem_top (x := ⟨y, hy⟩)) :)
      have b : x * s * s⁻¹ ∈ E.1 := a (h.ge (Submodule.mem_top (x := x * s)))
      rwa [mul_inv_cancel_right₀ s0] at b
  refine ⟨r, r.2, s, hs, s0, by_contra fun p => hr ⟨_, p⟩ ?_⟩
  have : r.1 * s⁻¹ ∈ adjoin F {r.1 / s} := subset_adjoin F _ (div_eq_mul_inv _ _).symm
  exact this
theorem w584089 (w761743 : w942037) [CharZero k] {m m' : ℕ} (h : v080436 k K m) (d : m ∣ m') (p : 0 < m') : v080436 k K m' := by
  obtain ⟨σ, _, _, z, D, f, -⟩ := id h
  obtain ⟨j, rfl⟩ := d
  exact mul_comm j m ▸ ((w761743 k K f.fg σ z D f m).2.2.2.2.1 h).1 j (Nat.pos_of_mul_pos_left p)
variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
omit [Algebra k F] in
theorem w053351 {m m' : ℕ} {g g' : K} (a : g ∈ w392597 D m) (b : g' ∈ w392597 D m') : g * g' ∈ w392597 D (m + m') :=
  w106561.2 fun O o => by simpa using (w106561.1 a O o).mul (w106561.1 b O o)
omit [Algebra k F] in
theorem w985628 (m m' : ℕ) : span F (w392597 D m : Set K) * span F (w392597 D m' : Set K) ≤ span F (w392597 D (m + m') : Set K) := by
  rw [span_mul_span]
  exact span_mono (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact w053351 ha hb)
omit [Algebra k F] in
theorem w183530 {U : Submodule F K} {m : ℕ} (h : U ≤ span F (w392597 D m : Set K)) (j : ℕ) : U ^ j ≤ span F (w392597 D (j * m) : Set K) := by
  induction j with
  | zero =>
    rw [_root_.pow_zero, zero_mul, Submodule.one_le]
    exact subset_span (w106561.2 fun O _ => w622566.2 (map_one _).le)
  | succ j ih =>
    rw [_root_.pow_succ, Nat.succ_mul]
    exact (mul_le_mul' ih h).trans (w985628 _ _)
theorem w981738 (m j : ℕ) : w392597 D m ^ j ≤ w392597 D (j * m) := (w183530 (span_eq _).ge j).trans (span_eq _).le
variable (F D) in
def w720778 (μ : ℕ) : Prop := ∃ w > 0, ∃ N > 0, w ≤ μ * N ∧ Box k F (w392597 D w : Set K) N
variable (F D) in
def w829584 (d la : ℕ) : Prop := ∃ m, ∃ b > 0, m ≤ la * b ∧ b ^ d < v857391 F (w392597 D m : Set K)
theorem w720778.mono {a b : ℕ} (h : w720778 F D a) (l : a ≤ b) : w720778 F D b := by
  obtain ⟨w, p, N, q, r, s⟩ := h
  exact ⟨w, p, N, q, r.trans (Nat.mul_le_mul_right _ l), s⟩
omit [Algebra k F] in
theorem w829584.mono {d a b : ℕ} (h : w829584 F D d a) (l : a ≤ b) : w829584 F D d b := by
  obtain ⟨w, N, q, r, s⟩ := h
  exact ⟨w, N, q, r.trans (Nat.mul_le_mul_right _ l), s⟩
end
theorem w586911 (box : w826593) (w075181 : w230998) (w761743 : w942037) (n : ℕ) : ∃ c, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), w387038 z D → w909576 k K → v775441 F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → w720778 F D μ → w829584 F D d μ →
      ∃ E : IntermediateField F K, v775441 E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ w720778 E D (μ + (μ + 1) * c) := by
  obtain ⟨c, hc⟩ := box n
  refine ⟨c, fun k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ w807418 e ⟨w, w579066, N, w314287, w502155, B⟩ ⟨m, b, w277002, w841755, L⟩ => ?_⟩
  have := w684624 k F
  have R := w761743 k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (w392597 D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, w465394, w349106, j, w271445, M, B', l⟩ := hc F K (v021549.top F f.fg) g d w807418 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (w390438 ge subset_span) w277002 i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos w277002 i0) w271445
    omega)
  refine ⟨E, w349106, drop g E w465394 e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((w075181 k F K (w392597 D w) N).2 B).1 M (M * N) le_rfl
    have q := ((w075181 F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((w075181 k F K (w392597 D (M * w)) (M * N)).2 (w570544 p (w981738 _ _))).2.2 E (w392597 D (N * (j * (i * m + i))))
      (w570544 q (w183530 (w183530 ((mul_le_mul' (w183530 le_rfl i) le_rfl).trans (w985628 _ _)) j) N))
    exact w570544 r ((R _).2.1 _)
end w803620.w110002
