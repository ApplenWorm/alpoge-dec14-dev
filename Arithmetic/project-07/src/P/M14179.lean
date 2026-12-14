module
public import P.M12132
public import P.M71823

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w854413 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 2 → α) → M) :
    ∑ v, F v = ∑ a, ∑ b, F ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma w538272 {α M : Type*} [Fintype α] [AddCommMonoid M]
    (F : Matrix (Fin 2) (Fin 2) α → M) :
    ∑ Z, F Z = ∑ a, ∑ b, ∑ c, ∑ d, F !![a, b; c, d] := by
  change ∑ r : Fin 2 → Fin 2 → α, F (Matrix.of r) = ∑ a, ∑ b, ∑ c, ∑ d, F !![a, b; c, d]
  rw [w854413, w854413 (fun w575353 => ∑ r1, F (Matrix.of ![w575353, r1]))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [w854413]

private lemma w326186 (c : ZMod p) :
    ∑ a : ZMod p, ZMod.stdAddChar (a * c) = if c = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

private lemma w709445 (s t : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, ZMod.stdAddChar (a * s + b * t) =
      if s = 0 ∧ t = 0 then (p : ℂ) ^ 2 else 0 := by
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, w326186]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht, sq]

private lemma w044369 (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    w246524 (w246524 φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ w : Fin 2 → ZMod p, ∑ v : Fin 2 → ZMod p,
      ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) =
        if w 0 = Y 0 1 ∧ w 1 = Y 1 1 then (p : ℂ) ^ 2 else 0 := by
    intro w
    rw [w854413]
    have h : ∀ a b : ZMod p, ZMod.stdAddChar (w 0 * ![a, b] 1 - w 1 * ![a, b] 0) *
        ZMod.stdAddChar (![a, b] 0 * Y 1 1 - ![a, b] 1 * Y 0 1) =
        ZMod.stdAddChar (a * (Y 1 1 - w 1) + b * (w 0 - Y 0 1)) := by
      intro a b
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [h, w709445, sub_eq_zero]
    exact if_congr ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩ rfl rfl
  calc w246524 (w246524 φ) Y
      = ∑ w : Fin 2 → ZMod p, ((p : ℂ)⁻¹ * (p : ℂ)⁻¹ * φ !![Y 0 0, w 0; Y 1 0, w 1]) *
          ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
            ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) := by
        simp only [w246524, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring
    _ = φ Y := by
        simp_rw [key]
        rw [w854413]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Finset.sum_eq_single (Y 0 1), Finset.sum_eq_single (Y 1 1)]
        · have hY : !![Y 0 0, Y 0 1; Y 1 0, Y 1 1] = Y := (Matrix.eta_fin_two Y).symm
          rw [hY]
          simp only [and_self, ite_true]
          field_simp
        · intro b _ hb
          simp [hb]
        · simp
        · intro a _ ha
          simp [ha]
        · simp

private lemma w281644 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 (w390277 f) Y = w246524 f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ Z : Matrix (Fin 2) (Fin 2) (ZMod p), ∑ v : Fin 2 → ZMod p,
      ZMod.stdAddChar (w624301 !![Y 0 0, v 0; Y 1 0, v 1] Z) *
        ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) =
        ZMod.stdAddChar (Y 0 0 * Z 1 1 - Y 1 0 * Z 0 1) *
          if Z 0 0 = Y 0 1 ∧ Z 1 0 = Y 1 1 then (p : ℂ) ^ 2 else 0 := by
    intro Z
    rw [w854413]
    have h : ∀ a b : ZMod p, ZMod.stdAddChar (w624301 !![Y 0 0, ![a, b] 0; Y 1 0, ![a, b] 1] Z) *
        ZMod.stdAddChar (![a, b] 0 * Y 1 1 - ![a, b] 1 * Y 0 1) =
        ZMod.stdAddChar (Y 0 0 * Z 1 1 - Y 1 0 * Z 0 1) *
          ZMod.stdAddChar (a * (Y 1 1 - Z 1 0) + b * (Z 0 0 - Y 0 1)) := by
      intro a b
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [w624301, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    simp_rw [h, ← Finset.mul_sum, w709445, sub_eq_zero]
    congr 1
    exact if_congr ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩ rfl rfl
  calc w246524 (w390277 f) Y
      = ∑ Z, ((p : ℂ)⁻¹ * ((p : ℂ) ^ 2)⁻¹ * f Z) * ∑ v : Fin 2 → ZMod p,
          ZMod.stdAddChar (w624301 !![Y 0 0, v 0; Y 1 0, v 1] Z) *
            ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1) := by
        simp only [w246524, w390277, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring
    _ = w246524 f (Y * !![0, -1; 1, 0]) := by
        simp_rw [key]
        rw [w538272]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        rw [Finset.sum_eq_single (Y 0 1)]
        · simp only [w246524, Finset.mul_sum]
          rw [w854413]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (Y 1 1)]
          · refine Finset.sum_congr rfl fun d _ => ?_
            simp [Matrix.mul_apply, Fin.sum_univ_two]
            field_simp
            rw [show -(Y 1 0 * b) + Y 0 0 * d = Y 0 0 * d - Y 1 0 * b by ring]
          · intro c _ hc
            simp [hc]
          · simp
        · intro a _ ha
          simp [ha]
        · simp

private lemma w641888 {φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hφ : ∀ X, φ (-X) = φ X)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : w246524 φ (-Y) = w246524 φ Y := by
  unfold w246524
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Fin 2 → ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : !![(-Y) 0 0, (-u) 0; (-Y) 1 0, (-u) 1] = -!![Y 0 0, u 0; Y 1 0, u 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Equiv.neg_apply]
  rw [hm, hφ]
  congr 2
  simp only [Pi.neg_apply, Matrix.neg_apply]
  ring

private lemma w019225 {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (φ : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 (fun Y => ∑ i, c i * φ i Y) X = ∑ i, c i * w246524 (φ i) X := by
  simp only [w246524, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  ring

private lemma w029890 (c : ℂ) (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 (fun Y => c * φ Y) X = c * w246524 φ X := by
  simp only [w246524, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

private lemma w238131 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 (fun Z => ZMod.stdAddChar (-Z.det) * f Z) Y =
      w246524 f (Y * !![1, 1; 0, 1]) := by
  unfold w246524
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hM : !![(Y * !![1, 1; 0, 1] : Matrix _ _ _) 0 0, v 0;
      (Y * !![1, 1; 0, 1] : Matrix _ _ _) 1 0, v 1] = !![Y 0 0, v 0; Y 1 0, v 1] := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  beta_reduce
  rw [hM, mul_comm (ZMod.stdAddChar (-Matrix.det _)), mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

private lemma w768767 {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {c : ℂ}
    (hU : ∀ X, w390277 (fun Y => ZMod.stdAddChar (-Y.det) * v Y) X = c * v X)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w246524 v (Y * w660490 p) = c * w246524 v Y := by
  have hM : w660490 p = !![0, -1; 1, 0] * !![1, 1; 0, 1] := by
    simp [w660490]
  rw [hM, ← Matrix.mul_assoc, ← w238131, ← w281644,
    funext hU, w029890]

private lemma w531589 {σ ι : Type*} [Finite ι] [DecidableEq (σ → ℂ)]
    (P : ι → σ → ℂ) (i₀ : ι) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (P i) g = if P i = P i₀ then 1 else 0 := by
  have := Fintype.ofFinite ι
  let s : ∀ i, P i ≠ P i₀ → σ := fun i hi => Classical.choose (Function.ne_iff.1 hi)
  have hs : ∀ i (hi : P i ≠ P i₀), P i (s i hi) ≠ P i₀ (s i hi) := fun i hi =>
    Classical.choose_spec (Function.ne_iff.1 hi)
  refine ⟨∏ i, if hi : P i = P i₀ then 1 else
    MvPolynomial.C (P i₀ (s i hi) - P i (s i hi))⁻¹ *
      (MvPolynomial.X (s i hi) - MvPolynomial.C (P i (s i hi))), fun j => ?_⟩
  rw [map_prod]
  split_ifs with hj
  · refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · simp
    · have : P i₀ (s i hi) - P i (s i hi) ≠ 0 := sub_ne_zero.2 (hs i hi).symm
      simp [hj, this]
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj]

private lemma w637532 (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (Y₀ Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ)
    (P : GL (Fin 2) (ZMod p) → Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} → ℂ)
    (hP : P = fun (h : GL (Fin 2) (ZMod p)) (w136914 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) =>
      w709496 w136914.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ w136914.2.1) τ) :
    ∑ m ∈ g.support, g.coeff m * w597505 (MvPolynomial.monomial m 1) Y₀ 0 Y τ =
      ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        MvPolynomial.eval (P h) g else 0 := by
  subst hP
  unfold w597505
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · conv_rhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  · simp

private lemma w327030 {B : ℂ → ℂ} {c : ℂ} (hB : AnalyticAt ℂ B c) (k : ℕ) {l : ℕ}
    (hl : l ≤ k) : iteratedDeriv l (fun z => (z - c) ^ k * B z) c =
      if l = k then k.factorial * B c else 0 := by
  have h := iteratedDeriv_mul (n := l) (x := c) (f := fun z => (z - c) ^ k) (g := B)
    (by fun_prop) hB.contDiffAt
  have w462571 : ∀ i, iteratedDeriv i (fun z => (z - c) ^ k) c =
      if i = k then (k.factorial : ℂ) else 0 := fun i => by
    rw [iteratedDeriv_comp_sub_const (f := fun z : ℂ => z ^ k)]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  refine h.trans ?_
  simp only [w462571]
  split_ifs with hlk
  · subst hlk
    rw [Finset.sum_eq_single l] <;> simp +contextual
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ k := by have := Finset.mem_range.1 hi; omega
    simp [this]

private noncomputable def w771556 (h : GL (Fin 2) (ZMod p)) (z : ℂ)
    (w136914 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  w709496 w136914.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ w136914.2.1) (ofComplex z)

private noncomputable def w851997 (h : GL (Fin 2) (ZMod p)) (u : Fin 2 → ZMod p) : ℂ → ℂ :=
  dslope (fun z => w709496 0 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) (ofComplex z))
    (ρ : ℂ)

private noncomputable def w738681 (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (u : Fin 2 → ZMod p) (k : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (z : ℂ) : ℂ :=
  ∑ Y₀, w Y₀ * ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    MvPolynomial.eval (w771556 h z) g * w851997 h u z ^ k else 0

private lemma w702131 (hE : w032589)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {u : Fin 2 → ZMod p} (hu : u ≠ 0) (k : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : AnalyticAt ℂ (w738681 g w u k Y) (ρ : ℂ) := by
  refine Finset.analyticAt_fun_sum _ fun Y₀ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun h _ => ?_)
  split_ifs
  · refine AnalyticAt.mul ?_ (AnalyticAt.pow ?_ k)
    · induction g using MvPolynomial.induction_on with
      | C a => simpa using analyticAt_const
      | add P Q hP hQ =>
        simp only [map_add]
        exact hP.add hQ
      | mul_X P i hP =>
        simp only [map_mul, MvPolynomial.eval_X]
        exact hP.mul
          (w973155 hE i.1 (w860992 h i.2.2))
    · obtain ⟨q, hq⟩ := w973155 hE 0 (w860992 h hu)
      exact ⟨_, hq.has_fpower_series_dslope_fslope⟩
  · exact analyticAt_const

private lemma w553738
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (u : {v : Fin 2 → ZMod p // v ≠ 0}) (k : ℕ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (z : ℂ) :
    ∑ Y₀, w Y₀ * ∑ m ∈ (g * MvPolynomial.X (0, u) ^ k).support,
      (g * MvPolynomial.X (0, u) ^ k).coeff m *
        w597505 (MvPolynomial.monomial m 1) Y₀ 0 Y (ofComplex z) =
      (z - ρ) ^ k * w738681 g w u k Y z := by
  simp only [w637532 _ _ Y (ofComplex z) (fun h => w771556 h z) rfl, w738681,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · have hq : w771556 h z (0, u) = (z - ρ) * w851997 h u z := by
      rw [w851997, ← smul_eq_mul, sub_smul_dslope, ofComplex_apply, w385095, sub_zero]
      rfl
    rw [map_mul, map_pow, MvPolynomial.eval_X, hq, mul_pow]
    ring
  · simp

open Classical in
private lemma w439305 (hW : w341627) (hE : w032589) (hS : w786731)
    (hp : 6 < p) {g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ}
    (hg : ∀ h : GL (Fin 2) (ZMod p), MvPolynomial.eval (w771556 h ρ) g =
      if w771556 h ρ = w771556 1 ρ then 1 else 0) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (w836948 : ∀ Y, w (Y * w660490 p) = (ρ : ℂ) ^ (2 * k) * w Y) {u : Fin 2 → ZMod p} (hu : u ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    w738681 g w u k Y ρ = ((Finset.univ.filter fun h : GL (Fin 2) (ZMod p) =>
      w771556 h ρ = w771556 1 ρ).card : ℂ) * w006526 u ^ k * w Y := by
  simp only [w738681, hg, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hiff : ∀ Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p), Y = Y₀ * h.val ↔ Y₀ = Y * h⁻¹.val := fun Y₀ =>
    ⟨fun e => by simp [e], fun e => by simp [e]⟩
  simp only [hiff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hh
  · obtain ⟨i, hi⟩ := w133100 hS hp h fun v w573381 => by
      simpa [w771556] using congrFun hh (2, ⟨v, w573381⟩)
    have key := w153348 hW hE hw w836948 i (Y * h⁻¹.val) hu
    rw [← hi, Units.inv_mul_cancel_right] at key
    rw [w851997, dslope_same]
    simp only [one_mul, Nat.cast_one]
    exact key.trans (mul_comm _ _)
  · simp

theorem w279968 (hW : w341627) (hE : w032589) (hG : w673922)
    (hS : w786731) (w513829 : w207341) (hR : w964972) (hO : w828645) (hp : 1000 ≤ p)
    (k : ℕ) (hk : k < 3) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (w573381 : ∀ X, v (-X) = v X)
    (hU : ∀ X, w390277 (fun Y => ZMod.stdAddChar (-Y.det) * v Y) X =
      Complex.exp (2 * π * Complex.I / 3) ^ (2 * k) * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ),
      (∀ i, w935269 (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z))
          (Complex.exp (2 * π * Complex.I / 3)) = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z))
          (Complex.exp (2 * π * Complex.I / 3)) = v X := by
  classical
  rw [w660254] at hU ⊢
  obtain ⟨g, hg⟩ := w531589 (fun h : GL (Fin 2) (ZMod p) => w771556 h ρ) 1
  have hu : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  set N : ℂ := ((Finset.univ.filter fun h : GL (Fin 2) (ZMod p) =>
    w771556 h ρ = w771556 1 ρ).card : ℂ) with hN
  have w595136 : N ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)
  have hs := w063858 hE hS w513829 hR hO (by omega) hu
  have w532320 : (k.factorial : ℂ) ≠ 0 := by interval_cases k <;> simp
  set c : ℂ := (k.factorial * (N * w006526 (![1, 0] : Fin 2 → ZMod p) ^ k))⁻¹ with hc
  set w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Y => c * w246524 v Y with hw
  have w107972 : ∀ Y, w738681 g w ![1, 0] k Y ρ = (k.factorial : ℂ)⁻¹ * w246524 v Y := by
    intro Y
    rw [w439305 hW hE hS (by omega) (by convert hg) (fun Y => by
      simp only [hw, w641888 w573381]) (fun Y => by
      simp only [hw, w768767 hU, mul_left_comm]) hu, ← hN, hw, hc]
    field_simp
  set G := g * MvPolynomial.X (0, ⟨![1, 0], hu⟩) ^ k with hG'
  let ι := Matrix (Fin 2) (Fin 2) (ZMod p) × G.support
  let F' : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ := fun i =>
    w154874 (MvPolynomial.monomial i.2.1 1) i.1 0
  let a' : ι → ℂ := fun i => w i.1 * G.coeff i.2.1
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, F' ∘ e.symm, a' ∘ e.symm, fun i =>
    w868824 hW hE hG _ _ _, fun X => ?_⟩
  have w990265 : (fun z => ∑ i, (a' ∘ e.symm) i * (F' ∘ e.symm) i X (ofComplex z)) = fun z =>
      (z - ρ) ^ k * w246524 (fun Y => w738681 g w ![1, 0] k Y z) X := by
    funext z
    rw [show ∑ i, (a' ∘ e.symm) i * (F' ∘ e.symm) i X (ofComplex z) =
      ∑ i, a' i * F' i X (ofComplex z) from
        Equiv.sum_comp e.symm (fun i => a' i * F' i X (ofComplex z))]
    simp only [F', w154874]
    rw [← w019225, ← w029890]
    congr 1
    funext Y
    rw [← w553738 g w ⟨_, hu⟩, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Y₀ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort G.support]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  have han : AnalyticAt ℂ (fun z => w246524 (fun Y => w738681 g w ![1, 0] k Y z) X)
      (ρ : ℂ) := analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun u _ =>
    (w702131 hE g w hu k _).mul analyticAt_const)
  rw [w990265]
  refine ⟨fun l hl => ?_, ?_⟩
  · simp [w327030 han k hl.le, hl.ne]
  · simp only [w327030 han k le_rfl, ite_true, w107972]
    rw [w029890, w044369, mul_inv_cancel_left₀ w532320]

end w387988
