module
public import P.M39248

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

theorem w559672.w304049 {s : w119141} (inf good : Bool) {L : Set s.w114624}
    {c : Fin (w406514 s.σ.g 4) → s.w114624} (hc : ∀ l, c l ∈ L)
    {γ : Fin (w406514 s.σ.g 4) → Fin (w406514 s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.w095456 * s.β.d)
    {i : Fin (w406514 s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.w387067) :
    ∃ t : w559672 s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : w852238 s.σ.g → K) l,
        ∏ j, u j ^ (t.w986759 l j : ℕ) = ∏ a, u (s.w158312 a) ^ γ l a := by
  let e : Fin (w406514 s.σ.g 4) → w852238 s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.w158312 a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.w095456 * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            w986759 := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            w818079 := fun l a j => ⟨e l j + if j = s.w158312 a then 1 else 0, by
              have := he l j
              show _ < s.σ.w095456 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            w138903 := hc
            w472522 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.w158312 a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem w559672.w638511 {s : w119141} (inf good : Bool) {L : Set s.w114624}
    {c : Fin (w406514 s.σ.g 4) → s.w114624} (hc : ∀ l, c l ∈ L) {γ : Fin (w406514 s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.w095456 * s.β.d) {i : Fin (w406514 s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.w387067) :
    ∃ t : w559672 s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : w852238 s.σ.g → K) l, ∏ j, u j ^ (t.w986759 l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (w406514 s.σ.g 4) → w852238 s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.w095456 * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            w986759 := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            w818079 := fun l a j => ⟨e l j + if j = s.w158312 a then 1 else 0, by
              have := he l j
              show _ < s.σ.w095456 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            w138903 := hc
            w472522 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem w119141.w168852 (s : w119141) :
    s.σ.w095456 * s.β.d * (4 * s.w682452) ≤ s.w387067 ∧
      4 * s.w682452 + s.σ.w095456 * s.β.d ≤ s.w387067 ∧
      s.σ.w095456 * s.β.d * ((8 * s.σ.w095456 + 2) * s.w682452) ≤ s.w387067 := by
  have hk : 1 ≤ Fintype.card (w852238 s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.w095456 := by
    have := s.σ.two_le
    unfold v088177.w095456
    omega
  have hy : 1 ≤ s.w682452 := by
    have : 1 ≤ s.σ.w095456 ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold w119141.w682452
    omega
  have hW : 4 * s.w682452 ≤ (8 * s.σ.w095456 + 2) * s.w682452 := Nat.mul_le_mul_right _ (by omega)
  show s.σ.w095456 * s.β.d * (4 * s.w682452) ≤ Fintype.card (w852238 s.σ.g) * (s.σ.w095456 * s.β.d + 1) *
      ((8 * s.σ.w095456 + 2) * s.w682452) ∧
    4 * s.w682452 + s.σ.w095456 * s.β.d ≤ Fintype.card (w852238 s.σ.g) * (s.σ.w095456 * s.β.d + 1) *
      ((8 * s.σ.w095456 + 2) * s.w682452) ∧
    s.σ.w095456 * s.β.d * ((8 * s.σ.w095456 + 2) * s.w682452) ≤
      Fintype.card (w852238 s.σ.g) * (s.σ.w095456 * s.β.d + 1) * ((8 * s.σ.w095456 + 2) * s.w682452)
  generalize (8 * s.σ.w095456 + 2) * s.w682452 = W at hW ⊢
  generalize s.σ.w095456 * s.β.d = x
  generalize s.w682452 = y at hy hW ⊢
  generalize Fintype.card (w852238 s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) {f : w962455 s.σ.g → X.K}

theorem w447674 (hf : ∀ i, f i ∈ X.w404988 i.1.1) (t : w559672 s) (sc : w852238 s.σ.g → X.F)
    (l a : Fin (w406514 s.σ.g 4)) :
    C.w205987 f t sc l a = ((C.v761929 (t.line l)).w021049
      ((C.v761929 (t.line l)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w986759 l c : ℕ))).coeff (t.index l) * sc (s.w158312 a) := by
  have w728137 : ∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w818079 l a c : ℕ) =
      sc (s.w158312 a) • ((C.v761929 (t.line l)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w986759 l c : ℕ)) := by
    simp_rw [t.w472522, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.v761929 (t.line l)).v024771 ((C.v761929 (t.line l)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w986759 l c : ℕ)) :=
    ((C.w214601 hf (t.line l) (s.w158312 a)).mul
      (Frame.w435129 (fun c => (C.w214601 hf (t.line l) c).smul (sc c)) _)).1
  show ((C.v761929 (t.line l)).w021049 (∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w818079 l a c : ℕ))).coeff
    (t.index l) = _
  rw [w728137, Frame.w071165 hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem w431803 (hf : ∀ i, f i ∈ X.w404988 i.1.1) (t : w559672 s) {sc : w852238 s.σ.g → X.F}
    (w890153 : ∀ a, sc (s.w158312 a) ≠ 0) {M : Matrix (Fin (w406514 s.σ.g 4)) (Fin (w406514 s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.v761929 (t.line l)).w021049
      ((C.v761929 (t.line l)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w986759 l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.w205987 f t sc = 1 ∧ ∀ a j, sc (s.w158312 a) * N a j = M a j := by
  have w895881 : C.w205987 f t sc = (Matrix.of fun l a => ((C.v761929 (t.line l)).w021049
      ((C.v761929 (t.line l)).triv 4 (f ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w986759 l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (w406514 s.σ.g 4)) (Fin (w406514 s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.w158312 a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.w447674 hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.w158312 a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [w895881, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (w890153 a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (w890153 a), one_mul]

end w433795

end w439130.w250134
