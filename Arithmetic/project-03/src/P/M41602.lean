module
public import P.M43091
public import P.M41472

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [w523590 k L]
variable {A : w385141 k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [w523590 k L] in
theorem w449565.v915263 (h : w449565 A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [w125730, e, isAlgebraic_zero]

omit [IsAlgClosed k] [w523590 k L] in
private theorem w069631 (D : w385141 k L) (P : v921748 k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [w523590 k L] in
private theorem w828137 {D : w385141 k L} {s₀ : L} {P : v921748 k L} (h : w279540 D s₀ P) :
    P.v121985 s₀ = -D P := by
  rw [v921748.v121985, h, WithZero.log_exp]

omit [IsAlgClosed k] [w523590 k L] in
private theorem w061313 {D : w385141 k L} {s₀ : L} {P : v921748 k L} (hs : s₀ ≠ 0)
    (h : P.v121985 s₀ = -D P) : w279540 D s₀ P := by
  rw [w279540, P.w719894 hs, h, neg_neg]

private theorem w323835 {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    w269440 k (s₁ / s₀ ^ m) = w269440 k s₁ - (m : ℤ) • w269440 k s₀ := by
  rw [div_eq_mul_inv, w837436 h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    w282975, neg_smul, sub_eq_add_neg]

theorem w227921 {s₀ s₁ : L} (h₀ : s₀ ∈ w169090 A) (h₁ : s₁ ∈ w169090 A) (w776291 : s₀ ≠ 0) (w621076 : s₁ ≠ 0)
    (w559697 : ∀ P, w279540 A s₀ P ∨ w279540 A s₁ P) : (w269440 k (s₁ / s₀))⁻ = w269440 k s₀ + A := by
  ext P
  have e := w323835 (k := k) w776291 w621076 1
  rw [pow_one] at e
  have a := (w904456 w776291).1 h₀ P
  have b := (w904456 w621076).1 h₁ P
  rw [w069631, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, w042603,
    w042603]
  rcases w559697 P with c | c <;> have := w828137 c <;> simp <;> omega

theorem w449565.w720516 (h : w449565 A s) : (w269440 k (w125730 s))⁻ = w269440 k (s 0) + A :=
  w227921 (h.mem 0) (h.mem 1) h.v915263.1 h.v915263.2 h.free

theorem w449565.v596929 (h : w449565 A s) : (finrank k⟮w125730 s⟯ L : ℤ) = A.degree := by
  rw [← w674317 h.transcendental, h.w720516, map_add, w559978, zero_add]

theorem w449565.w709603 (h : w449565 A s) (P : v921748 k L) :
    P.1 (w125730 s) ≤ 1 ↔ w279540 A (s 0) P := by
  have e := congrArg (· P) h.w720516
  simp only [w069631, Finsupp.add_apply, w042603] at e
  rw [← v921748.w866371]
  constructor
  · intro hx
    exact w061313 h.v915263.1 (by omega)
  · intro hx
    have := w828137 hx
    omega

theorem w449565.w115947 (h : w449565 A s) (m : ℕ) (w : L) :
    w ∈ w169090 ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ w169090 ((m : ℤ) • (w269440 k (w125730 s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [w756711 hw, w756711 (div_ne_zero hw (pow_ne_zero _ h.v915263.1)),
    w323835 h.v915263.1 hw, h.w720516, smul_add]
  abel_nf

theorem w449565.w698734 (h : w449565 A s) : w949413 s ∈ w169090 (w269440 k (w125730 s))⁻ := by
  simpa [w949413] using (h.w115947 1 (s 2)).1 (by simpa using h.mem 2)

theorem w449565.w926467 (h : w449565 A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, w788771 A s G := by
  have hsep : w903725 k (w125730 s) := w847999 h.transcendental
    h.w477668 (by rwa [← Int.cast_natCast, h.v596929])
  obtain ⟨G, hG, hd⟩ := w591944 hsep h.w477668 h.w698734
  exact ⟨G, h, hG, hd, hsep⟩

theorem w788771.v416253 (h : w788771 A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.w284285.natDegree_eq, h.v596929]

omit [IsAlgClosed k] [w523590 k L] in
theorem w788771.w161028 (h : w788771 A s G) : w984198 s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.v915263.1) (h.w284285.w417036.2 h.w346957)

omit [IsAlgClosed k] [w523590 k L] in
theorem w788771.w095843 (h : w788771 A s G) :
    w984198 s G = s 0 * w853463 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.w639936.v367928.w442375 h.v915263.1, w984198, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.w284285.v708298]
  rfl

omit [IsAlgClosed k] [w523590 k L] in
private theorem w146075 {u : L} (hu : u ∈ w169090 A) (i : ℕ) : u ^ i ∈ w169090 ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using w459524.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using w491780 ih hu

omit [IsAlgClosed k] [w523590 k L] in
theorem w541707 {w u v : L} (hw : w ∈ w169090 A) (hu : u ∈ w169090 A) (w573381 : v ∈ w169090 A) (d : ℕ)
    (q : k[X][Y]) : w853463 d q w u v ∈ w169090 ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ w491780 (w491780 (w146075 hu i) (w146075 w573381 j)) (w146075 hw _)

omit [IsAlgClosed k] [w523590 k L] in
theorem w788771.w600727 (h : w788771 A s G) :
    w984198 s G ∈ w169090 ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.w284285.v708298
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.w095843, ← e]
  exact w491780 (h.mem 0) (w541707 (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem w788771.w476935 (h : w788771 A s G) (P : v921748 k L) :
    w279540 ((G.natDegree : ℤ) • A) (w984198 s G) P ↔ w966096 (w125730 s) (w949413 s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (w125730 s) (w949413 s) (derivative G)
  have hn := h.w284285.v708298
  have h0 := h.v915263.1
  have hg : gy ≠ 0 := h.w284285.w417036.2 h.w346957
  have w941003 : s 0 ^ (n - 1) * gy ∈ w169090 (((n - 1 : ℕ) : ℤ) • A) := by
    have := w541707 (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.w639936.v367928.w442375 h0] at this
  have b₀ := (w904456 h0).1 (h.mem 0) P
  have b₁ := (w904456 (mul_ne_zero (pow_ne_zero _ h0) hg)).1 w941003 P
  have o₁ : P.v121985 (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.v121985 (s 0) + P.v121985 gy := by
    rw [P.v232594 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.w674486]
  have o : P.v121985 (w984198 s G) = (n : ℤ) * P.v121985 (s 0) + P.v121985 gy := by
    rw [w984198, P.v232594 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.w674486]
  have hgy : P.1 gy = 1 ↔ P.v121985 gy = 0 := by
    rw [P.w719894 hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [w966096, h.w709603, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := w828137 hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.v121985 (s 0) = -A P := by nlinarith
    refine ⟨w061313 h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine w061313 (h.w161028) ?_
    rw [o, w828137 hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem w788771.w116917 (h : w788771 A s G) {m : ℕ} {w : L}
    (hw : w ∈ w169090 ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ w856334 (m + G.natDegree - 1) q ∧
      w * w853463 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        w853463 (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.v915263.1
  obtain ⟨q, hq, hd, e⟩ := h.w284285.w165018 h.w639936 h.w346957
    ((h.w115947 m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.w639936.v367928.w442375 h0, hd.w442375 h0, ← w125730, ← w949413, ← e,
    Nat.add_sub_assoc h.w284285.v708298, pow_add]
  field_simp

end w439130.w250134
