module
public import P.M08533
public import P.M41472

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [w523590 k K] in
private theorem w245975 (P : v921748 k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.w866371 _).1 (by rw [P.w621130])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [w523590 k K] in
private theorem w101582 (P : v921748 k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.w866371 _).1 (by rw [P.w621130]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem w703181 {A : w385141 k K} (hA : 2 * (w236986 k K : ℤ) ≤ A.degree) (Q : v921748 k K) :
    ∃ f ∈ w169090 A, w279540 A f Q := by
  have h1 := w691504 (D := A) (by omega)
  have h2 := w691504 (D := A - v749107 Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : w169090 (A - v749107 Q) < w169090 A := Submodule.lt_of_le_of_finrank_lt_finrank
    (w916034 (sub_le_self _ (by simp))) (by change v750528 _ < v750528 _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, w893083 hf hf'⟩

omit [IsAlgClosed k] [w523590 k K] in
private theorem w069631 (D : w385141 k K) (P : v921748 k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w213406 (D : w385141 k K) (P : v921748 k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [w523590 k K] in
private theorem v331342 (P : v921748 k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.v121985 f := by
  rw [P.w719894 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem w008291.w188078 (h : w008291 ξ s π d a) (w458178 : η ≠ 0) (hη : η ∈ w943667 k ξ w) (i : Fin r)
    (w472461 : ∀ P : v921748 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.v121985 η + w * w963748 k ξ P = 1) {e v : ℕ}
    (w573381 : 4 * d + 2 ≤ v) {Q : v921748 k K} (hQ : Q.v121985 (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ w943667 k ξ v, ∃ D ∈ w943667 k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      w279540 ((v : ℤ) • w963748 k ξ) T Q := by
  obtain ⟨w551961, w795580, -, -, -⟩ := h.v288850 (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (w408814 (k := k) h.w346957).1
  have hg := h.w508246
  let E : w385141 k K := (w269440 k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.v121985 τ - e) 0 := fun P => by simp [E, w042603]
  have w076856 : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * w236986 k K - 8) * d : ℕ) : ℤ) = (8 * (w236986 k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have w525367 : E.degree ≤ (8 * (w236986 k K : ℤ) - 8) * d := by
    rw [← hc, ← w795580]
    have := w563048.V.w094055.w073840 (D := (w269440 k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, w213406, hE, w042603]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast w573381
  have w728137 := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * w236986 k K - 2 by omega)
  obtain ⟨T, hT, w082438⟩ := w703181 (A := (v : ℤ) • w963748 k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have w089491 : E Q = 0 := by rw [hE, hQ]; simp
  have w404670 : T ≠ 0 := w082438.v915263
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero w404670 (pow_ne_zero _ w458178)) w551961
  refine ⟨T, w916034 (sub_le_self _ w076856) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have w018422 := (w904456 w458178).1 hη
    have hT' := (w904456 w404670).1 hT
    refine (w904456 hD0).2 fun P => ?_
    have w212253 : P.v121985 (T * η ^ e / τ) + P.v121985 τ = P.v121985 T + e * P.v121985 η := by
      rw [← P.v232594 hD0 w551961, div_mul_cancel₀ _ w551961, P.v232594 w404670 (pow_ne_zero _ w458178), ← zpow_natCast,
        P.w674486]
    have a1 := hT' P
    have a2 := w018422 P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := w472461 P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.v121985 τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.v121985 τ ≤ 0 := not_lt.1 fun c => hz ((v331342 P w551961).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.v121985 η + w * w963748 k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold w279540 at w082438 ⊢
    rw [w082438, Finsupp.sub_apply, w089491, sub_zero]

theorem w008291.w632665 (h : w008291 ξ s π d a) (w458178 : η ≠ 0) (i : Fin r)
    (w472461 : ∀ P : v921748 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.v121985 η + w * w963748 k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * w236986 k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ w943667 k ξ (v e))
    (hD : ∀ e, D e ∈ w943667 k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : v921748 k K), Q.v121985 (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      w279540 ((v e : ℤ) • w963748 k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ w943667 k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ w943667 k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨w551961, w795580, hle, hfin, -⟩ := h.v288850 (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := w963748 k ξ with w591657
  have hW := (w408814 (k := k) h.w346957).1
  have hg := h.w508246
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have w556389 : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have w146431 : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have w937357 : ∀ P : v921748 k K, P.v121985 ξ = -1 → P.v121985 τ = -d := fun P hP => by
    have w218222 : ξ ≠ 0 := by rintro rfl; simp [v921748.v121985] at hP
    have := w101582 P (x := ξ) (by rw [P.w719894 w218222, hP, neg_neg]) hq
    rw [w556389, w146431] at this
    exact w345134 this
  have hreg : ∀ P : v921748 k K, 0 ≤ P.v121985 ξ → 0 ≤ P.v121985 τ := fun P hP => by
    have := w245975 P ξ (π - C (a i))
    rw [w556389, max_eq_left ((P.w866371 _).1 hP), one_pow] at this
    exact (P.w866371 _).2 this
  have hsP : ∀ P : v921748 k K, P.v121985 s + 4 * W P = max (-P.v121985 ξ) 0 := fun P => by
    have := congrArg (fun D : w385141 k K => D P) h.w720516
    simp only [w069631, Finsupp.add_apply, Finsupp.smul_apply, w042603, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have w123358 : ∀ n : ℕ, s ^ n ∈ w169090 (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (w904456 (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.w674486, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.v121985 s := by have := hsP P; have := le_max_right (-P.v121985 ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with w119769
  have w416294 : U ≠ 0 := mul_ne_zero w551961 (pow_ne_zero _ hs0)
  have w600352 : ∀ P : v921748 k K, 0 ≤ P.v121985 U + 4 * d * W P ∧ (P.v121985 τ ≤ 0 → P.v121985 U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.v121985 U = P.v121985 τ + d * P.v121985 s := by
      rw [w119769, P.v232594 w551961 (pow_ne_zero _ hs0), ← zpow_natCast, P.w674486]
    have e2 := hsP P
    rcases (h.w595605 P).eq_or_lt with h1 | h1
    · have w694113 := w937357 P h1.symm
      have w033666 : P.v121985 s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have w574061 : P.v121985 U + 4 * d * W P = 0 := by linear_combination e1 + w694113 + (d : ℤ) * w033666
      exact ⟨w574061.ge, fun _ => w574061⟩
    · have w694113 := hreg P (by omega)
      have w033666 : P.v121985 s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have w574061 : P.v121985 U + 4 * d * W P = P.v121985 τ := by linear_combination e1 + (d : ℤ) * w033666
      exact ⟨by rw [w574061]; exact w694113, fun h' => by rw [w574061]; omega⟩
  have w612980 : U ∈ w169090 (((4 * d : ℕ) : ℤ) • W) := (w904456 w416294).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(w600352 P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let w340883 : ℤ := 4 * M - 4 * d - 2
  have w513829 : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = w340883 • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, w340883]
    linarith
  let φ : ((e : Fin c) → w169090 (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((w169090 (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have w507410 : LinearMap.range φ ≤ w169090 (w340883 • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => w513829 e ▸ w491780 (w491780 (hT e) (hD e)) (u e).2
  have hS : {P : v921748 k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ w169090 (w340883 • W - v749107 Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (v331342 Q w551961).1 hQ
    have hnc : Q.v121985 τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.v121985 τ - 1).toNat, by omega⟩
    have he0 : Q.v121985 τ = e0.val + 1 := by simp only [e0]; omega
    have w082438 := hex e0 Q he0
    have w404670 := w082438.v915263
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero w404670 (pow_ne_zero _ w458178) this.symm
    have w655617 : w279540 (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (w788324 hD0).2 (by
      have e1 := congrArg Q.v121985 (hfac e0)
      rw [Q.v232594 w551961 hD0, Q.v232594 w404670 (pow_ne_zero _ w458178), ← zpow_natCast, Q.w674486] at e1
      have e2 := (w788324 w404670).1 w082438
      have w694113 := w472461 Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * w694113)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, w697562⟩ := w703181 (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (w082438.mul w655617).mul w697562
    rw [w513829 e0] at hxQ
    exact w322116 hxQ (hle' hx)
  obtain ⟨V, hV, w941642⟩ := w251077 w507410 hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : v921748 k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (w269440 k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [w213406, Finsupp.zero_apply, w042603]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((v331342 P w551961).2 c))
    rw [h0, map_zero] at w795580
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') w795580.symm
  have hV0 : V ≠ 0 := w279540.v915263 (A := w340883 • W) (P := P₀)
    (w941642 P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have w559697 : ∀ P, w279540 (((4 * d : ℕ) : ℤ) • W) U P ∨ w279540 (w340883 • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (w941642 P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((w788324 w416294).2 ?_)
      have := (w600352 P).2 (not_lt.1 fun c => hz ((v331342 P w551961).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := w841424 (D := ((4 * M : ℕ) : ℤ) • W) w612980 (w507410 hV) w416294 hV0 w559697 (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - w340883 = 2 := by simp only [w340883]; push_cast; ring
    rw [this]; omega)
  have w630804 : s ^ M ∈ w169090 (((4 * M : ℕ) : ℤ) • W) := w123358 M
  rw [hsup] at w630804
  obtain ⟨y, ⟨al, w789970, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 w630804
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := w491780 (w123358 d) w789970
    rwa [add_sub_cancel] at this
  · have := w491780 (u e).2 hbe
    refine w916034 (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, w340883]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, w119769, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end w439130.w250134
