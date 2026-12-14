module
public import P.M83537

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]
variable {A : w385141 k L} {n : ℕ}

omit [IsAlgClosed k] [w523590 k L] in
private theorem w323253 {w : L} (hw : w ∈ w169090 A) (j : ℕ) : w ^ j ∈ w169090 ((j : ℤ) • A) := by
  induction j with
  | zero => simp [w459524]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact w491780 ih hw

omit [IsAlgClosed k] [w523590 k L] in
private theorem w454275 {io : Type} {e : io → L} (he : ∀ a, e a ∈ w169090 A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ w169090 ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [w459524]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using w491780 (w323253 (he a) b) ih

omit [IsAlgClosed k] [w523590 k L] in
theorem w351483 {io : Type} {e : io → L} (he : ∀ a, e a ∈ w169090 A) (m : ℕ) :
    w104117 k e m ≤ w169090 ((m : ℤ) • A) := by
  rw [w104117, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ w169090 _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact w454275 he d

private theorem w788771.w813222 {s : Fin 3 → L} {G : k[X][Y]}
    (h : w788771 A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ w169090 ((m : ℤ) • A)) :
    ∃ q : k[X][Y], w856334 (m + G.natDegree) q ∧
      w * w984198 s G = w853463 (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.w116917 hw
  have h0 := h.tow449565.v915263.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.w095843, mul_left_comm, he, hq.w442375 h0, hq'.w442375 h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem w714335 {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : w788771 A s G) (h' : w788771 A s' G') (hA : A.degree = n)
    (hg : 2 * w236986 k L + 1 ≤ n)
    (hcov : ∀ P, w966096 (w125730 s) (w949413 s) G P ∨ w966096 (w125730 s') (w949413 s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ w169090 ((m : ℤ) • A)) :
    ∃ al ∈ w169090 (((m - j * n : ℕ) : ℤ) • A), ∃ w741901 ∈ w169090 (((m - j * n : ℕ) : ℤ) • A),
      w = w984198 s G ^ j * al + w984198 s' G' ^ j * w741901 := by
  have w462571 {t : Fin 3 → L} {F : k[X][Y]} (ht : w788771 A t F) :
      F.natDegree = n ∧ w984198 t F ^ j ∈ w169090 (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, w966096 (w125730 t) (w949413 t) F P →
          w279540 (((j * n : ℕ) : ℤ) • A) (w984198 t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.v416253; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := w323253 ht.w600727 j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.w476935 P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, w708344⟩ := w462571 h
  obtain ⟨-, w837062, w921049⟩ := w462571 h'
  have hg' : (2 * w236986 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have w795580 : 2 * (w236986 k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, w789970, rfl⟩, _, ⟨w741901, w337525, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((w841424 hH w837062 (pow_ne_zero _ h.w161028)
      (pow_ne_zero _ h'.w161028) (fun P => (hcov P).imp (w708344 P) (w921049 P)) w795580).le hw)
  rw [hD] at w789970 w337525
  exact ⟨al, w789970, w741901, w337525, rfl⟩

theorem w073522 {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : w788771 A s G)
    (h' : w788771 A s' G') (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n)
    (hcov : ∀ P, w966096 (w125730 s) (w949413 s) G P ∨ w966096 (w125730 s') (w949413 s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ w169090 ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], w856334 (m - n) q ∧ w856334 (m - n) q' ∧
      w = w853463 (m - n) q (s 0) (s 1) (s 2) * w984198 s G +
        w853463 (m - n) q' (s' 0) (s' 1) (s' 2) * w984198 s' G' := by
  obtain ⟨al, w789970, w741901, w337525, rfl⟩ := w714335 h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.v416253; omega
  have hN' : G'.natDegree = n := by have := h'.v416253; omega
  obtain ⟨q, hq, he⟩ := h.w813222 (by omega) w789970
  obtain ⟨q', hq', w681963⟩ := h'.w813222 (by omega) w337525
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' w681963
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← w681963]
  ring

theorem w921432 {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : w788771 A s G)
    (h' : w788771 A s' G') (hA : A.degree = n) (hg : 2 * w236986 k L + 1 ≤ n)
    (hcov : ∀ P, w966096 (w125730 s) (w949413 s) G P ∨ w966096 (w125730 s') (w949413 s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ w169090 ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], w856334 m q ∧ w856334 m q' ∧
      w = w853463 m q (s 0) (s 1) (s 2) + w853463 m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, w789970, w741901, w337525, rfl⟩ := w714335 h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.v416253; omega
  have hN' : G'.natDegree = n := by have := h'.v416253; omega
  obtain ⟨q, hq, he⟩ := h.w813222 (by omega) w789970
  obtain ⟨q', hq', w681963⟩ := h'.w813222 (by omega) w337525
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' w681963
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← w681963]
  ring

theorem w069505 {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * w236986 k L + 1 ≤ n) (hc : w368040 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = w169090 A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    w104117 k e m = w169090 ((m : ℤ) • A) := by
  have w681963 : ∀ a, e a ∈ w169090 A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (w351483 w681963 m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := w648506 (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := w921432 h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      w816767 e la i ∈ w104117 k e 1 := by
    rw [w489454]
    exact w060966 e (la i)
  exact add_mem (w628809 (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (w628809 (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem w798727 {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * w236986 k L + 1 ≤ n) (hc : w368040 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = w169090 A) {u v N : ℕ} {U V : L}
    (hU : U ∈ w169090 ((u : ℤ) • A)) (hV : V ∈ w169090 ((v : ℤ) • A)) (w416294 : U ≠ 0) (hV0 : V ≠ 0)
    (w559697 : ∀ P, w279540 ((u : ℤ) • A) U P ∨ w279540 ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ w169090 ((N : ℤ) • A)) :
    ∃ b ∈ w104117 k e (N - u), ∃ b' ∈ w104117 k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * w236986 k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have w795580 : 2 * (w236986 k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((w841424 hU hV w416294 hV0 w559697 w795580).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [w069505 hA hg hc he (by omega)]
  · rwa [w069505 hA hg hc he (by omega)]

end w439130.w250134
