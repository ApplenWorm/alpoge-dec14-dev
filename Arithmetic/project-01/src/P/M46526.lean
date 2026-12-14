import Mathlib
import P.M59773
import P.M09811
import P.M52925
import P.M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w442773

open w733392.w556726 w733392.w556726.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem w756208 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    w416677 δ μ (φ b) = φ (w416677 δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [w649762.w585299, w649762.w585299,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem w465682 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    w416677 δ (μ + Finsupp.single j 1) b = w416677 δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [w649762.w585299, w649762.w585299]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        w756208 (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem w478140 {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have w220781 : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [w220781]
  simp [Nat.factorial_succ]
  ring

theorem w293314 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (w283498 δ α b) = w283498 δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show w283498 δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = w283498 δ α (δ j b) μ
  unfold w283498
  rw [w465682 δ hc, w478140]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem w465444 {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem w117211 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (w283498 δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show w283498 δ α b 0 = α b
  unfold w283498 w416677
  simp

theorem w559505 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : w416677 δ μ g = g ∨ w416677 δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [w649762.w585299]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem w251722 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : w283498 δ α g = 0 := by
  ext μ
  show w283498 δ α g μ = 0
  unfold w283498
  rcases w559505 δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem w199355 {n : ℕ} {X : Type} (δ : Fin n → X → X) (w233421 w712057 : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (w233421 b) = w233421 (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (w712057 b) = w712057 (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (w233421 b) = MvPowerSeries.constantCoeff (w712057 b))
    (b : X) : w233421 b = w712057 b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (w233421 b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (w712057 b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t w340218 =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have w713276 : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((w340218 (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ w713276 this
    exact key k

end Gen

section Res

variable {k : ℕ}

def w103471 (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def w422235 (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := w103471 f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, w649762.w417803, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← w649762.w781545, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have w277002 : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← w277002, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem w263510 (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (w422235 k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end w733392.w556726.w442773

namespace w733392.w556726.w442773

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

theorem w787337 (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem w372740 {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem w239856 {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section w053146

variable {l : ℂ} (Λ : v885827 l)

def w952567 (i : Fin 4) : Derivation ℂ w605389 w605389 :=
  (2 * w188252 i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (w315688 i) (Polynomial.derivative (Λ.w249014 i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def w610698 (v : Fin 4 → ℂ) : Derivation ℂ w605389 w605389 := ∑ i, v i • w952567 Λ i

theorem w242150 (v : Fin 4 → ℂ) (i : Fin 4) : w610698 Λ v (w315688 i) = v i • (2 * w188252 i) := by
  simp only [w610698, w952567, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w315688,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, w188252]

theorem w657956 (v : Fin 4 → ℂ) (i : Fin 4) :
    w610698 Λ v (w188252 i) = v i • Polynomial.aeval (w315688 i) (Polynomial.derivative (Λ.w249014 i)) := by
  simp only [w610698, w952567, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w188252,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, w315688]

theorem w353428 (v : Fin 4 → ℂ) (i : Fin 4) : w610698 Λ v (w381392 i) = 0 := by
  simp only [w610698, w952567, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w381392,
    MvPolynomial.pderiv_X]
  simp

theorem w653999 (v : Fin 4 → ℂ) (i : Fin 4) : w610698 Λ v (w959806 i) = 0 := by
  simp only [w610698, w952567, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w959806,
    MvPolynomial.pderiv_X]
  simp

theorem w029394 (v : Fin 4 → ℂ) (i : Fin 4) : w279820 Λ v (w381392 i) = v i • (2 * w959806 i) := by
  simp only [w279820, w511744, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w381392,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, w959806]

theorem w262524 (v : Fin 4 → ℂ) (i : Fin 4) :
    w279820 Λ v (w959806 i) = v i • Polynomial.aeval (w381392 i) (Polynomial.derivative (Λ.w249014 i)) := by
  simp only [w279820, w511744, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w959806,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, w381392]

theorem w508723 (v : Fin 4 → ℂ) (i : Fin 4) : w279820 Λ v (w315688 i) = 0 := by
  simp only [w279820, w511744, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w315688,
    MvPolynomial.pderiv_X]
  simp

theorem w220407 (v : Fin 4 → ℂ) (i : Fin 4) : w279820 Λ v (w188252 i) = 0 := by
  simp only [w279820, w511744, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, w188252,
    MvPolynomial.pderiv_X]
  simp

def w359147 (D : Derivation ℂ w605389 w605389) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (w315688 i) = c (Sum.inl i) • (2 * w188252 i) ∧
    D (w188252 i) = c (Sum.inl i) • Polynomial.aeval (w315688 i) (Polynomial.derivative (Λ.w249014 i)) ∧
    D (w381392 i) = c (Sum.inr i) • (2 * w959806 i) ∧
    D (w959806 i) = c (Sum.inr i) • Polynomial.aeval (w381392 i) (Polynomial.derivative (Λ.w249014 i))

theorem w179561 (v : Fin 4 → ℂ) : w359147 Λ (w610698 Λ v) (Sum.elim v 0) := fun i =>
  ⟨w242150 Λ v i, w657956 Λ v i, by rw [w353428]; simp, by rw [w653999]; simp⟩

theorem w343683 (v : Fin 4 → ℂ) : w359147 Λ (w279820 Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [w508723]; simp, by rw [w220407]; simp, w029394 Λ v i, w262524 Λ v i⟩

theorem w417602 {D1 D2 : Derivation ℂ w605389 w605389} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : w359147 Λ D1 c1) (h2 : w359147 Λ D2 c2) (p : w605389) : D1 (D2 p) = D2 (D1 p) := by
  refine w372740 D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (w315688 i)) = D2 (D1 (w315688 i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, w239856, w239856, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (w188252 i)) = D2 (D1 (w188252 i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (w381392 i)) = D2 (D1 (w381392 i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, w239856, w239856, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (w959806 i)) = D2 (D1 (w959806 i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem w619311 {D : Derivation ℂ w605389 w605389} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : w359147 Λ D c)
    (i : Fin 4) : D (w188252 i ^ 2 - Polynomial.aeval (w315688 i) (Λ.w249014 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem w156431 {D : Derivation ℂ w605389 w605389} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : w359147 Λ D c)
    (i : Fin 4) : D (w959806 i ^ 2 - Polynomial.aeval (w381392 i) (Λ.w249014 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem w089065 (v w : Fin 4 → ℂ) (p : w704041) : Λ.w269440 v (Λ.w269440 w p) = Λ.w269440 w (Λ.w269440 v p) := by
  refine w372740 _ _ (fun k => ?_) p
  rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.w269440 v (Λ.w269440 w (w139685 i)) = Λ.w269440 w (Λ.w269440 v (w139685 i))
    rw [w123888.w813909, w123888.w813909, Derivation.map_smul, Derivation.map_smul, w239856, w239856,
      w123888.w853439, w123888.w853439]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.w269440 v (Λ.w269440 w (w491099 i)) = Λ.w269440 w (Λ.w269440 v (w491099 i))
    rw [w123888.w853439, w123888.w853439, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, w123888.w813909, w123888.w813909]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem w620472 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.w269440 v (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, w123888.w813909, w123888.w853439]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem w009036 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (w315688 i) = w139685 i := by simp [spec, w315688, w139685]
theorem w406553 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (w188252 i) = w491099 i := by simp [spec, w188252, w491099]
theorem w557024 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (w381392 i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, w381392]
theorem w666539 (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (w959806 i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, w959806]

theorem w897623 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (w610698 Λ v (X k)) = Λ.w269440 v (spec Q (X k)) := by
  rcases k with k | k <;> rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (w610698 Λ v (w315688 i)) = Λ.w269440 v (spec Q (w315688 i))
    rw [w242150, w009036, w123888.w813909, map_smul, map_mul, w406553, map_ofNat]
  · show spec Q (w610698 Λ v (w188252 i)) = Λ.w269440 v (spec Q (w188252 i))
    rw [w657956, w406553, w123888.w853439, map_smul, ← Polynomial.aeval_algHom_apply, w009036]
  · show spec Q (w610698 Λ v (w381392 i)) = Λ.w269440 v (spec Q (w381392 i))
    rw [w353428, w557024, map_zero, MvPolynomial.derivation_C]
  · show spec Q (w610698 Λ v (w959806 i)) = Λ.w269440 v (spec Q (w959806 i))
    rw [w653999, w666539, map_zero, MvPolynomial.derivation_C]

theorem w533754 (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : w605389) :
    spec Q (w610698 Λ v h) = Λ.w269440 v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, w897623, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def w472041 (P Q : Fin 8 → ℂ) : w605389 →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem w240187 (P Q : Fin 8 → ℂ) (h : w605389) :
    MvPolynomial.aeval P (spec Q h) = w472041 P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = w472041 P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, w472041]
  exact DFunLike.congr_fun e h

theorem w792350 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.w249014 i) = (t + algebraMap ℂ A (v150566 l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.w683382 i).g₂ / 4) * (t + algebraMap ℂ A (v150566 l / 3)) -
        algebraMap ℂ A ((Λ.w683382 i).g₃ / 4) := by
  simp [v885827.w249014, w069397]

theorem w583721 {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.w249014 i)) =
      3 * (t + algebraMap ℂ A (v150566 l / 3)) ^ 2 - algebraMap ℂ A ((Λ.w683382 i).g₂ / 4) := by
  simp only [v885827.w249014, w069397, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def w396367 (i : Fin 4) : w605389 := w315688 i - w381392 i

def w168050 (l : ℂ) (i : Fin 4) : w605389 :=
  -(w188252 i * w396367 i ^ 3 + (w188252 i - w959806 i) * (w733580 l i - w315688 i * w396367 i ^ 2))

theorem w581808 : (C (v150566 l) : w605389) = 3 * C (v150566 l / 3) := by
  rw [← map_ofNat (C : ℂ →+* w605389) 3, ← map_mul]
  congr 1
  ring

theorem w222981 {D : Derivation ℂ w605389 w605389} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : w359147 Λ D c) (i : Fin 4) :
    w396367 i * D (w733580 l i) - 2 * w733580 l i * D (w396367 i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * w168050 l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (w959806 i - w188252 i)) *
          (w188252 i ^ 2 - Polynomial.aeval (w315688 i) (Λ.w249014 i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (w959806 i - w188252 i)) *
          (w959806 i ^ 2 - Polynomial.aeval (w381392 i) (Λ.w249014 i)) := by
  simp only [w733580, w396367, w168050, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [w792350, w583721, MvPolynomial.algebraMap_eq, w581808, map_add]
  ring

theorem w880483 {D : Derivation ℂ w605389 w605389} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : w359147 Λ D c) (i : Fin 4) :
    w396367 i * D (w168050 l i) - 3 * w168050 l i * D (w396367 i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (w733580 l i + C (v150566 l / 3) * w396367 i ^ 2) ^ 2 - C ((Λ.w683382 i).g₂ / 4) * w396367 i ^ 4) =
      ((-3) * (C ((Λ.w683382 i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (v150566 l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (w381392 i)^3 + (-3) * (C (c (Sum.inr i))) * (w188252 i)^2 + (3) * (C ((Λ.w683382 i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (w315688 i)^3 + (3) * (C (c (Sum.inl i))) * (C (v150566 l / 3))^3 + (3) * (C (c (Sum.inl i))) * (w188252 i)^2 + (-9) * (C (c (Sum.inr i))) * (w381392 i) * (C (v150566 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) * (w381392 i)^2 + (-6) * (C (c (Sum.inr i))) * (w381392 i) * (w315688 i)^2 + (-6) * (C (c (Sum.inl i))) * (w959806 i) * (w188252 i) + (-3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) + (-3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inl i))) * (w381392 i) + (-3) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) * (w315688 i)^2 + (-3) * (C (c (Sum.inl i))) * (w381392 i) * (w315688 i)^2 + (3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) + (3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inr i))) * (w381392 i) + (3) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) * (w315688 i)^2 + (3) * (C (c (Sum.inr i))) * (w315688 i) * (w381392 i)^2 + (6) * (C (c (Sum.inr i))) * (w959806 i) * (w188252 i) + (6) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) * (w381392 i)^2 + (6) * (C (c (Sum.inl i))) * (w315688 i) * (w381392 i)^2 + (9) * (C (c (Sum.inl i))) * (w381392 i) * (C (v150566 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) * (w381392 i) * (w315688 i) + (6) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) * (w381392 i) * (w315688 i)) * (w188252 i ^ 2 - Polynomial.aeval (w315688 i) (Λ.w249014 i)) +
        ((-3) * (C ((Λ.w683382 i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (v150566 l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (w315688 i)^3 + (-3) * (C (c (Sum.inl i))) * (w959806 i)^2 + (3) * (C ((Λ.w683382 i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (v150566 l / 3))^3 + (3) * (C (c (Sum.inr i))) * (w959806 i)^2 + (3) * (C (c (Sum.inl i))) * (w381392 i)^3 + (-9) * (C (c (Sum.inl i))) * (w315688 i) * (C (v150566 l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (w959806 i) * (w188252 i) + (-6) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) * (w315688 i)^2 + (-6) * (C (c (Sum.inl i))) * (w315688 i) * (w381392 i)^2 + (-3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) + (-3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inr i))) * (w315688 i) + (-3) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) * (w381392 i)^2 + (-3) * (C (c (Sum.inr i))) * (w315688 i) * (w381392 i)^2 + (3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) + (3) * (C ((Λ.w683382 i).g₂ / 4)) * (C (c (Sum.inl i))) * (w315688 i) + (3) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) * (w381392 i)^2 + (3) * (C (c (Sum.inl i))) * (w381392 i) * (w315688 i)^2 + (6) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) * (w315688 i)^2 + (6) * (C (c (Sum.inr i))) * (w381392 i) * (w315688 i)^2 + (6) * (C (c (Sum.inl i))) * (w959806 i) * (w188252 i) + (9) * (C (c (Sum.inr i))) * (w315688 i) * (C (v150566 l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (v150566 l / 3)) * (w381392 i) * (w315688 i) + (6) * (C (c (Sum.inr i))) * (C (v150566 l / 3)) * (w381392 i) * (w315688 i)) * (w959806 i ^ 2 - Polynomial.aeval (w381392 i) (Λ.w249014 i)) := by
  simp only [w733580, w396367, w168050, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [w792350, w583721, MvPolynomial.algebraMap_eq, w581808, map_add]
  ring

end w053146

theorem w078711 (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (w713276 : U.w229205 L c a ≠ U.w229205 L c b) :
    U.w229205 L c (a + b) = ((U.w904413 L a - U.w904413 L b) / (U.w229205 L c a - U.w229205 L c b)) ^ 2 - c -
        U.w229205 L c a - U.w229205 L c b ∧
      U.w904413 L (a + b) = -((U.w904413 L a - U.w904413 L b) / (U.w229205 L c a - U.w229205 L c b) *
        (U.w229205 L c (a + b) - U.w229205 L c a) + U.w904413 L a) := by
  have key := (w926505 L c).1 a b
  rw [w402317.w033038 L c ha, w402317.w033038 L c hb, w402317.w033038 L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne w713276] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨w456038, w475049⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne w713276] at w456038 w475049
  have k1' : U.w229205 L c (a + b) = ((U.w904413 L a - U.w904413 L b) / (U.w229205 L c a - U.w229205 L c b)) ^ 2 - c -
      U.w229205 L c a - U.w229205 L c b := by
    rw [w456038]; simp only [WeierstrassCurve.Affine.addX, U.w745393]; ring
  refine ⟨k1', ?_⟩
  rw [w475049, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← w456038,
    WeierstrassCurve.Affine.negY]
  simp only [U.w745393]; ring

section w703009

variable {l : ℂ} (Λ : v885827 l)

theorem w240570 (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.w683382 i).lattice) (hb : b ∉ (Λ.w683382 i).lattice)
    (hab : a + b ∉ (Λ.w683382 i).lattice) (w713276 : Λ.v617636 i a ≠ Λ.v617636 i b) :
    Λ.v617636 i (a + b) = ((Λ.v325544 i a - Λ.v325544 i b) ^ 2 - (v150566 l + Λ.v617636 i a + Λ.v617636 i b) *
        (Λ.v617636 i a - Λ.v617636 i b) ^ 2) * ((Λ.v617636 i a - Λ.v617636 i b)⁻¹) ^ 2 ∧
      Λ.v325544 i (a + b) = -(Λ.v325544 i a * (Λ.v617636 i a - Λ.v617636 i b) ^ 3 + (Λ.v325544 i a - Λ.v325544 i b) *
        (((Λ.v325544 i a - Λ.v325544 i b) ^ 2 - (v150566 l + Λ.v617636 i a + Λ.v617636 i b) * (Λ.v617636 i a - Λ.v617636 i b) ^ 2) -
          Λ.v617636 i a * (Λ.v617636 i a - Λ.v617636 i b) ^ 2)) * ((Λ.v617636 i a - Λ.v617636 i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := w078711 (Λ.w683382 i) (v150566 l) a b ha hb hab w713276
  have hd : Λ.v617636 i a - Λ.v617636 i b ≠ 0 := sub_ne_zero.mpr w713276
  have e1 : Λ.v617636 i (a + b) = ((Λ.v325544 i a - Λ.v325544 i b) / (Λ.v617636 i a - Λ.v617636 i b)) ^ 2 - v150566 l -
      Λ.v617636 i a - Λ.v617636 i b := h1
  have e2 : Λ.v325544 i (a + b) = -((Λ.v325544 i a - Λ.v325544 i b) / (Λ.v617636 i a - Λ.v617636 i b) *
      (Λ.v617636 i (a + b) - Λ.v617636 i a) + Λ.v325544 i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem w383492 (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.w683382 i).lattice) :
    Λ.v325544 i w ^ 2 = Polynomial.eval (Λ.v617636 i w) (Λ.w249014 i) :=
  (w123888.w239129 _ _ _ hw).symm

end w703009

end

end w733392.w556726.w442773

namespace w733392.w556726.w442773

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

def w203291 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (w733580 l i) * (Ω (w396367 i))⁻¹ ^ 2 else Ω (w381392 i))
    (fun i => if i ∈ J then Ω (w168050 l i) * (Ω (w396367 i))⁻¹ ^ 3 else Ω (w959806 i)) k

def w408686 (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ) :
    w704041 →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (w203291 l J Ω)

section w760293

variable {l : ℂ} (Λ : v885827 l) {n : ℕ} (J : Finset (Fin 4))

def w563263 : Ideal w605389 :=
  Ideal.span {p | (∃ i ∈ J, p = w188252 i ^ 2 - Polynomial.aeval (w315688 i) (Λ.w249014 i)) ∨
    ∃ i, p = w959806 i ^ 2 - Polynomial.aeval (w381392 i) (Λ.w249014 i)}

theorem w800873 {i : Fin 4} (hi : i ∈ J) : w188252 i ^ 2 - Polynomial.aeval (w315688 i) (Λ.w249014 i) ∈ w563263 Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem w527429 (i : Fin 4) : w959806 i ^ 2 - Polynomial.aeval (w381392 i) (Λ.w249014 i) ∈ w563263 Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem w185865 (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    w408686 l J Ω (w139685 i) = if i ∈ J then Ω (w733580 l i) * (Ω (w396367 i))⁻¹ ^ 2 else Ω (w381392 i) := by
  unfold w408686 w139685
  rw [MvPolynomial.aeval_X]
  simp only [w203291, Fin.addCases_left]

theorem w361690 (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    w408686 l J Ω (w491099 i) = if i ∈ J then Ω (w168050 l i) * (Ω (w396367 i))⁻¹ ^ 3 else Ω (w959806 i) := by
  unfold w408686 w491099
  rw [MvPolynomial.aeval_X]
  simp only [w203291, Fin.addCases_right]

theorem w531364 (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ)
    (w196474 : Fin n → Derivation ℂ w605389 w605389) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, w359147 Λ (w196474 j) (c j))
    (w619250 : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (w976298 : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (w196474 j H))
    (w523325 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (w225853 : ∀ p ∈ w563263 Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (w396367 i)) ≠ 0) (j : Fin n) (b : w704041) :
    MvPowerSeries.pderiv j (w408686 l J Ω b) = w408686 l J Ω (Λ.w269440 (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (w408686 l J Ω (X k)) =
      w408686 l J Ω (Λ.w269440 (vec j) (X k)) := by
    intro k
    rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : w704041) = w139685 i := rfl
      rw [hk, w123888.w813909, map_smul, map_mul, map_ofNat, w185865, w361690]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (w396367 i) * (Ω (w396367 i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : w396367 i * w196474 j (w733580 l i) - 2 * w733580 l i * w196474 j (w396367 i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * w168050 l i ∈ w563263 Λ J := by
          rw [w222981 Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (w800873 Λ J hi))
            (Ideal.mul_mem_left _ _ (w527429 Λ J i))
        have key := w225853 _ mem
        simp only [map_sub, map_mul, map_ofNat, w523325] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', w976298, w976298,
          w619250 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (w396367 i))⁻¹ ^ 3) * key +
          (-(Ω (w196474 j (w733580 l i))) * (Ω (w396367 i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, w976298, (hCD j i).2.2.1, w619250, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, w523325, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : w704041) = w491099 i := rfl
      rw [hk, w123888.w853439, map_smul, ← Polynomial.aeval_algHom_apply, w185865, w361690]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, w583721]
        have hinv : Ω (w396367 i) * (Ω (w396367 i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : w396367 i * w196474 j (w168050 l i) - 3 * w168050 l i * w196474 j (w396367 i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (w733580 l i + C (v150566 l / 3) * w396367 i ^ 2) ^ 2 - C ((Λ.w683382 i).g₂ / 4) * w396367 i ^ 4) ∈
              w563263 Λ J := by
          rw [w880483 Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (w800873 Λ J hi))
            (Ideal.mul_mem_left _ _ (w527429 Λ J i))
        have key := w225853 _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, w523325] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', w976298, w976298,
          w619250 j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (w396367 i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.w683382 i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (w396367 i)) ^ 3 * (Ω (w396367 i))⁻¹ ^ 3 + (Ω (w396367 i)) ^ 2 * (Ω (w396367 i))⁻¹ ^ 2 +
              Ω (w396367 i) * (Ω (w396367 i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (v150566 l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (w396367 i)) ^ 3 * (Ω (w396367 i))⁻¹ ^ 3 + (Ω (w396367 i)) ^ 2 * (Ω (w396367 i))⁻¹ ^ 2 +
              Ω (w396367 i) * (Ω (w396367 i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (v150566 l / 3) * Ω (w733580 l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (w396367 i) * (Ω (w396367 i))⁻¹ ^ 3 + (Ω (w396367 i))⁻¹ ^ 2) -
            Ω (w196474 j (w168050 l i)) * (Ω (w396367 i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, w583721, w976298, (hCD j i).2.2.2, w619250, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, w523325, w583721]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, w523325,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem w300500 (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (w203291 l J Ω k) = R k) (b : w704041) :
    MvPowerSeries.constantCoeff (w408686 l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (w408686 l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [w408686, h k]
  exact DFunLike.congr_fun e b

end w760293

end

end w733392.w556726.w442773

namespace w733392.w556726.w442773

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

theorem w678424 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    w283498 δ φ.toRingHom (a • b) = a • w283498 δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show w283498 δ φ.toRingHom (a • b) μ = a * w283498 δ φ.toRingHom b μ
  rw [w649762.w250852, w649762.w250852, w649762.w985894]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem w220969 {n : ℕ} (δ : Fin n → Derivation ℂ w605389 w605389) (φ : w605389 →ₐ[ℂ] ℂ) (a : ℂ) :
    w649762.w832008 δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : w605389) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show w283498 δ φ.toRingHom (a • 1) = _
  rw [w678424]
  show a • w649762.w832008 δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def w940373 (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (w422235 k).comp (w422235 (k + 1))

theorem w996702 {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : w940373 k (w283498 δ α b) = w283498 (fun j => δ j.succ.succ) α b := by
  ext μ
  show w283498 δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = w283498 (fun j => δ j.succ.succ) α b μ
  unfold w283498
  rw [w649762.w585299, w649762.w585299]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section w678714

variable {k : ℕ}

def w861256 (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def v511044 (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = w861256 a' b' g}

theorem w823968 {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    v511044 a b g ≤ v511044 a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem w863192 {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem w825999 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ v511044 a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ v511044 (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [w861256, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (w823968 (Nat.le_succ a) le_rfl g hy'))

theorem w373431 {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ v511044 a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ v511044 a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => w863192 _ _ f
    simp only [w861256]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (w823968 le_rfl (Nat.le_succ b) g hy'))

theorem w976479 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : w861256 a b (f * g) ∈ v511044 a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ v511044 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact w373431 ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact w825999 ih

theorem w886512 (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    w940373 k (w861256 a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = w940373 k (w861256 a' b' g)} := by
  have h := Ideal.mem_map_of_mem (w940373 k) (w976479 f g a b)
  rw [v511044, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end w678714

end

end w733392.w556726.w442773

namespace w733392.w556726.w442773

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

def w442250 (J : Finset (Fin 4)) (D : ℕ) : w605389 := ∏ i ∈ J, w396367 i ^ (2 * D)

theorem w958226 {l : ℂ} {n : ℕ} (Ω : w605389 →+* MvPowerSeries (Fin n) ℂ)
    (w523325 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (w795580 : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (w396367 i) * (Ω (w396367 i))⁻¹ = 1) :
    Ω (v037641 l J D F) = Ω (w442250 J D) * w408686 l J Ω (w843103 F) := by
  have hF : w408686 l J Ω (w843103 F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (w203291 l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [w843103, w408686, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (w442250 J D) = ∏ i, (if i ∈ J then Ω (w396367 i) ^ (2 * D) else 1) := by
    rw [w442250, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, w733392.w556726.Z.v037641, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, w523325, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (w396367 i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, w203291 l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (w396367 i) ^ (2 * D) else 1) *
        w203291 l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have w494011 : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (w795580 i)
  simp only [w203291, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (w396367 i) ^ (2 * D) = Ω (w396367 i) ^ (2 * D - 2 * μ i) * Ω (w396367 i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (w396367 i) ^ (2 * D - 2 * μ i) * Ω (w733580 l i) ^ μ i
        = Ω (w396367 i) ^ (2 * D - 2 * μ i) * Ω (w733580 l i) ^ μ i *
            (Ω (w396367 i) * (Ω (w396367 i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : v885827 l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def w318993 : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.w247127 (Fin.cons Λ.w187560 u)

def w381662 : Fin (m + 2) → Derivation ℂ w704041 w704041 := fun j => Λ.w269440 (w318993 Λ u j)

def w142557 : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.w247127) (Fin.cons (Sum.elim 0 Λ.w187560) (fun j => Sum.elim (u j) 0))

def w196474 : Fin (m + 2) → Derivation ℂ w605389 w605389 :=
  Fin.cons (w279820 Λ Λ.w247127) (Fin.cons (w279820 Λ Λ.w187560) (fun j => w610698 Λ (u j)))

theorem w262489 (j : Fin (m + 2)) : w359147 Λ (w196474 Λ u j) (w142557 Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [w196474, w142557, Fin.cons_zero]; exact w343683 Λ Λ.w247127
  · simp only [w196474, w142557, Fin.cons_zero, Fin.cons_succ]; exact w343683 Λ Λ.w187560
  · simp only [w196474, w142557, Fin.cons_succ]; exact w179561 Λ (u j)

theorem w891746 (j : Fin (m + 2)) (i : Fin 4) :
    w318993 Λ u j i = w142557 Λ u j (Sum.inl i) + w142557 Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [w318993, w142557, Fin.cons_zero, Fin.cons_succ]

theorem w626265 (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ v799669 J) (j : Fin (m + 2)) :
    ∀ i ∉ J, w142557 Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [w142557]
  · simp [w142557]
  · simp only [w142557, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem w096050 (i j : Fin (m + 2)) (b : w605389) :
    w196474 Λ u i (w196474 Λ u j b) = w196474 Λ u j (w196474 Λ u i b) :=
  w417602 Λ (w262489 Λ u i) (w262489 Λ u j) b

theorem w248930 (i j : Fin (m + 2)) (b : w704041) : w381662 Λ u i (w381662 Λ u j b) = w381662 Λ u j (w381662 Λ u i b) :=
  w089065 Λ _ _ b

def w978325 (P Q : Fin 8 → ℂ) : w605389 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  w649762.w832008 (w196474 Λ u) (w472041 P Q).toRingHom

def w679873 (R : Fin 8 → ℂ) : w704041 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  w649762.w832008 (w381662 Λ u) (MvPolynomial.aeval R).toRingHom

theorem w872439 (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : w605389) :
    MvPowerSeries.pderiv j (w978325 Λ u P Q H) = w978325 Λ u P Q (w196474 Λ u j H) :=
  w293314 _ (w096050 Λ u) _ j H

theorem w417026 (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : w704041) :
    MvPowerSeries.pderiv j (w679873 Λ u R b) = w679873 Λ u R (w381662 Λ u j b) :=
  w293314 _ (w248930 Λ u) _ j b

theorem w388821 (P Q : Fin 8 → ℂ) (H : w605389) :
    MvPowerSeries.constantCoeff (w978325 Λ u P Q H) = w472041 P Q H :=
  w117211 _ _ H

theorem w140312 (R : Fin 8 → ℂ) (b : w704041) :
    MvPowerSeries.constantCoeff (w679873 Λ u R b) = MvPolynomial.aeval R b :=
  w117211 _ _ b

theorem w912615 (P Q : Fin 8 → ℂ) (i : Fin 4) : w472041 P Q (w315688 i) = P (Fin.castAdd 4 i) := by
  simp [w472041, w315688]
theorem w809148 (P Q : Fin 8 → ℂ) (i : Fin 4) : w472041 P Q (w188252 i) = P (Fin.natAdd 4 i) := by
  simp [w472041, w188252]
theorem w894196 (P Q : Fin 8 → ℂ) (i : Fin 4) : w472041 P Q (w381392 i) = Q (Fin.castAdd 4 i) := by
  simp [w472041, w381392]
theorem w194406 (P Q : Fin 8 → ℂ) (i : Fin 4) : w472041 P Q (w959806 i) = Q (Fin.natAdd 4 i) := by
  simp [w472041, w959806]

theorem w195443 (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.w249014 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.w249014 i)) :
    ∀ p ∈ w563263 Λ J, w978325 Λ u P Q p = 0 := by
  have hle : w563263 Λ J ≤ RingHom.ker (w978325 Λ u P Q) := by
    rw [w563263, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine w251722 _ _ _ (fun j => w619311 Λ (w262489 Λ u j) i) ?_
      show w472041 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, w912615, w809148,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine w251722 _ _ _ (fun j => w156431 Λ (w262489 Λ u j) i) ?_
      show w472041 P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, w894196, w194406,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem w906004 (P Q : Fin 8 → ℂ) (i : Fin 4) :
    w472041 P Q (w396367 i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [w396367, map_sub, w912615, w894196]

theorem w123809 (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ v799669 J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.w249014 i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.w249014 i))
    (w713276 : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (w593010 : ∀ i ∈ J, R (Fin.castAdd 4 i) = w472041 P Q (w733580 l i) * (w472041 P Q (w396367 i))⁻¹ ^ 2)
    (w163894 : ∀ i ∈ J, R (Fin.natAdd 4 i) = w472041 P Q (w168050 l i) * (w472041 P Q (w396367 i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : w704041) :
    w408686 l J (w978325 Λ u P Q) b = w679873 Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (w978325 Λ u P Q (w396367 i)) ≠ 0 := by
    intro i hi
    rw [w388821, w906004]
    exact sub_ne_zero.mpr (w713276 i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (w203291 l J (w978325 Λ u P Q) k) = R k := by
    intro k
    rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [w203291, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, w388821, w388821, w593010 i hi]
      · rw [w388821, w894196, (hoff i hi).1]
    · simp only [w203291, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, w388821, w388821, w163894 i hi]
      · rw [w388821, w194406, (hoff i hi).2]
  refine w199355 (fun j => ⇑(Λ.w269440 (w318993 Λ u j))) _ _ (fun j b => ?_)
    (fun j b => w417026 Λ u R j b) (fun b => ?_) b
  · exact w531364 Λ J (w978325 Λ u P Q) (w196474 Λ u) (w142557 Λ u) (w318993 Λ u) (w262489 Λ u) (w891746 Λ u)
      (w626265 Λ u J hu) (w872439 Λ u P Q) (w220969 _ _) (w195443 Λ u J P Q hP hQ) hu0 j b
  · rw [w300500 J (w978325 Λ u P Q) R hgen, w140312]

theorem w706933 (P Q : Fin 8 → ℂ) (H : w605389) :
    w940373 m (w978325 Λ u P Q H) =
      w283498 (fun j => Λ.w269440 (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show w940373 m (w283498 (w196474 Λ u) (w472041 P Q).toRingHom H) = _
  rw [w996702]
  have hδ : (fun j : Fin m => w196474 Λ u j.succ.succ) = fun j => w610698 Λ (u j) := by
    funext j; simp [w196474, Fin.cons_succ]
  rw [hδ]
  ext μ
  show w283498 _ _ H μ = w283498 _ _ (spec Q H) μ
  unfold w283498
  rw [w756208 (fun j => Λ.w269440 (u j)) (fun j => w610698 Λ (u j)) (spec Q)
    (fun j b => w533754 Λ Q (u j) b)]
  congr 1
  exact (w240187 P Q _).symm

theorem w750326 (R : Fin 8 → ℂ) (b : w704041) :
    w940373 m (w679873 Λ u R b) = w283498 (fun j => Λ.w269440 (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show w940373 m (w283498 (w381662 Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [w996702]
  have hδ : (fun j : Fin m => w381662 Λ u j.succ.succ) = fun j => Λ.w269440 (u j) := by
    funext j; simp [w381662, w318993, Fin.cons_succ]
  rw [hδ]

theorem w275554 (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : w605389) :
    w978325 Λ u P Q (w104618 Λ κ H) = w861256 (κ 0) (κ 1) (w978325 Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (w978325 Λ u P Q x) =
      w978325 Λ u P Q (w279820 Λ Λ.w247127 x) := fun x => by
    rw [w872439]; simp [w196474, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (w978325 Λ u P Q x) =
      w978325 Λ u P Q (w279820 Λ Λ.w187560 x) := fun x => by
    rw [w872439]; simp [w196474, Fin.cons_zero, Fin.cons_succ]
  simp only [w861256]
  rw [w465444 _ _ _ h1 (κ 1) H, w465444 _ _ _ h0 (κ 0)]
  rfl

theorem w881625 (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : w704041) :
    w679873 Λ u R (Λ.w635076 κ b) = w861256 (κ 0) (κ 1) (w679873 Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (w679873 Λ u R x) =
      w679873 Λ u R (Λ.w269440 Λ.w247127 x) := fun x => by
    rw [w417026]; simp [w381662, w318993, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (w679873 Λ u R x) =
      w679873 Λ u R (Λ.w269440 Λ.w187560 x) := fun x => by
    rw [w417026]; simp [w381662, w318993, Fin.cons_zero, Fin.cons_succ]
  simp only [w861256]
  rw [w465444 _ _ _ h1 (κ 1) b, w465444 _ _ _ h0 (κ 0)]
  rfl

end Local

end

end w733392.w556726.w442773

namespace w733392.w556726.w442773

open w733392.w556726 w733392.w556726.Z MvPolynomial

noncomputable section

theorem w045451 {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem w702115 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    w472041 P Q (w733580 l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (v150566 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [w733580]
  simp only [map_sub, map_mul, map_pow, map_add, w912615, w809148, w894196, w194406,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem w883817 {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    w472041 P Q (w168050 l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (v150566 l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [w168050]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, w912615, w809148, w194406,
    w906004, w702115]

theorem w022254 {l : ℂ} (Λ : v885827 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal w704041)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (w795580 : ∀ i, F.degreeOf i < D) (w556180 : ∀ j, u j ∈ v799669 J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ v799669 J) (hgen : v893965 Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : w668408 Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      w254189 Λ u (p1 + γ) (spec (Λ.v034202 (z - p1)) (w104618 Λ κ (v037641 l J D F))) ∈
        w026291 Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ w641319 Λ F n, w254189 Λ u (z + γ) b ∈
      Ideal.span (w254189 Λ u (p1 + γ) '' w125429 Λ F D n p J Γ p1)) := by
  have w848113 : w815209 Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.v034202 (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.v034202 (p1 + γ) (Fin.castAdd 4 i)) (Λ.w249014 i) := by
    intro i hi
    rw [w123888.w832023, w123888.w125841]
    exact w383492 Λ i _ (w045451 ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.v034202 (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.v034202 (z - p1) (Fin.castAdd 4 i)) (Λ.w249014 i) := by
    intro i
    rw [w123888.w832023, w123888.w125841]
    exact w383492 Λ i _ (hz.2.1 i)
  have w713276 : ∀ i ∈ J, Λ.v034202 (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.v034202 (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [w123888.w832023, w123888.w832023]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have w196822 := fun i (hi : i ∈ J) => w240570 Λ i ((p1 + γ) i) ((z - p1) i)
    (w045451 ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact w848113 i)
    ((hz.2.2 γ hγ).2 i hi)
  have w593010 : ∀ i ∈ J, Λ.v034202 (z + γ) (Fin.castAdd 4 i) =
      w472041 (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w733580 l i) *
        (w472041 (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w396367 i))⁻¹ ^ 2 := by
    intro i hi
    rw [w702115, w906004]
    simp only [w123888.w832023, w123888.w125841]
    rw [hsum, (w196822 i hi).1]
  have w163894 : ∀ i ∈ J, Λ.v034202 (z + γ) (Fin.natAdd 4 i) =
      w472041 (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w168050 l i) *
        (w472041 (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w396367 i))⁻¹ ^ 3 := by
    intro i hi
    rw [w883817, w906004]
    simp only [w123888.w832023, w123888.w125841]
    rw [hsum, (w196822 i hi).2]
  have hoff : ∀ i ∉ J, Λ.v034202 (z + γ) (Fin.castAdd 4 i) = Λ.v034202 (z - p1) (Fin.castAdd 4 i) ∧
      Λ.v034202 (z + γ) (Fin.natAdd 4 i) = Λ.v034202 (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have w183926 : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [w183926, hpi]
    refine ⟨?_, ?_⟩
    · rw [w123888.w832023, w123888.w832023, e]
    · rw [w123888.w125841, w123888.w125841, e]
  have w873494 := w123809 Λ u J w556180 _ _ _ hP hQ w713276 w593010 w163894 hoff
  have w880413 : ∀ i ∈ J, w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w396367 i) *
      (w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w396367 i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [w388821, w906004]; exact sub_ne_zero.mpr (w713276 i hi))
  have hnum := w958226 (l := l) (w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1))) (w220969 _ _) J D F
    w795580 w880413
  rw [w873494] at hnum
  have w567160 : MvPowerSeries.constantCoeff
      (w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w442250 J D)) ≠ 0 := by
    rw [w388821, w442250, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, w906004]; exact pow_ne_zero _ (sub_ne_zero.mpr (w713276 i hi))
  have w184692 := MvPowerSeries.mul_inv_cancel _ w567160
  have w070575 : w679873 Λ u (Λ.v034202 (z + γ)) (w843103 F) =
      (w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (w442250 J D))⁻¹ *
        w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (v037641 l J D F) := by
    rw [hnum]
    linear_combination (-(w679873 Λ u (Λ.v034202 (z + γ)) (w843103 F))) * w184692
  have w203611 : ∀ H, w254189 Λ u (p1 + γ) (spec (Λ.v034202 (z - p1)) H) =
      w940373 m (w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) H) := fun H =>
    (w706933 Λ u _ _ H).symm
  have w120792 : ∀ b, w254189 Λ u (z + γ) b = w940373 m (w679873 Λ u (Λ.v034202 (z + γ)) b) := fun b =>
    (w750326 Λ u _ b).symm
  have w041014 : ∀ a' b', w940373 m (w861256 a' b' (w679873 Λ u (Λ.v034202 (z + γ)) (w843103 F))) =
      w254189 Λ u (z + γ) (Λ.w635076 ![a', b'] (w843103 F)) := by
    intro a' b'
    have h2 := w881625 Λ u (Λ.v034202 (z + γ)) ![a', b'] (w843103 F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [w120792, h2]
  have w143579 : ∀ a' b', w940373 m (w861256 a' b' (w978325 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) (v037641 l J D F))) =
      w254189 Λ u (p1 + γ) (spec (Λ.v034202 (z - p1)) (w104618 Λ ![a', b'] (v037641 l J D F))) := by
    intro a' b'
    have h2 := w275554 Λ u (Λ.v034202 (p1 + γ)) (Λ.v034202 (z - p1)) ![a', b'] (v037641 l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [w203611, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [w203611, w275554, hnum]
    refine Ideal.span_le.mpr ?_ (w886512 _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [w041014]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold w641319
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold w641319 at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, w254189 Λ u (z + γ) c =
        w649762.w832008 (fun j => Λ.w269440 (u j)) (MvPolynomial.aeval (Λ.v034202 (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : w649762.w832008 (fun j => Λ.w269440 (u j))
        (MvPolynomial.aeval (Λ.v034202 (z + γ))).toRingHom y = 0 := by
      have hle : w177493 Λ ≤ RingHom.ker (w649762.w832008 (fun j => Λ.w269440 (u j))
          (MvPolynomial.aeval (Λ.v034202 (z + γ))).toRingHom) := by
        rw [w177493, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine w251722 _ _ _ (fun j => w620472 Λ (u j) i) ?_
        exact w802271 l Λ (z + γ) w848113 _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have w428092 := Ideal.mem_map_of_mem (w649762.w832008 (fun j => Λ.w269440 (u j))
      (MvPolynomial.aeval (Λ.v034202 (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at w428092
    refine Ideal.span_le.mpr ?_ w428092
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, w120792, w881625, w070575]
    refine Ideal.span_le.mpr ?_ (w886512 _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [w143579]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end w733392.w556726.w442773

namespace w733392.w556726

theorem w564794 : w733392.w556726.Z.w213684 := by
  intro _ l Λ F D n p J Γ p1 m u w795580 w556180 hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (w442773.w022254 Λ F D n p J Γ p1 u w795580 w556180 hΓ hgen γ hγ z hz).1 κ hκ
  · rw [w733392.w556726.Z.w026291, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (w442773.w022254 Λ F D n p J Γ p1 u w795580 w556180 hΓ hgen γ hγ z hz).2 b hb

end w733392.w556726
