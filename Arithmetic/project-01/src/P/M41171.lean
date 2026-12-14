import Mathlib
import P.M68118
import P.M05344
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace w733392.w556726.w221342

open w733392.w556726 w733392.w556726.A MvPolynomial

noncomputable section

abbrev w254209 : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def w526532 (i : Fin 4) : w254209 := X (Sum.inl (Fin.castAdd 4 i))

def w328238 (i : Fin 4) : w254209 := X (Sum.inl (Fin.natAdd 4 i))

def w084578 (j : Fin 9) : w254209 := X (Sum.inr j)

def w325014 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def w672854 (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def w001209 (i : Fin 4) : w254209 := C 3 * w526532 i ^ 2 + C 2 * w084578 (w325014 i) * w526532 i + w084578 (w672854 i)

def w517678 (i : Fin 4) : Derivation ℤ w254209 w254209 :=
  (C 2 * w328238 i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + w001209 i • pderiv (Sum.inl (Fin.natAdd 4 i))

def w579783 (v : Fin 4 → ℤ) : Derivation ℤ w254209 w254209 := ∑ i, v i • w517678 i

def w344779 {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : w254209 →ₐ[ℤ] w704041 :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (w619250 l1 r j))))

lemma w394704 (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma w457017 (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => w394704 j i h.symm


section Gen

variable {l : ℂ} {Λ : v885827 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma w804841 : Λ.w249014 3 = Λ.w249014 2 := by simp [v885827.w249014, v885827.w683382]

lemma w953538 (H : v724991 Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (w139685 i) (Polynomial.derivative (Λ.w249014 i)) =
      C 3 * w139685 i ^ 2 + C 2 * C (ι (w619250 l1 r (w325014 i))) * w139685 i + C (ι (w619250 l1 r (w672854 i))) := by
  have w254759 : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.w249014 j = w733392.f l := by
    intro j hj
    have : Λ.w683382 j = Λ.L1 := by simp [v885827.w683382, hj]
    simp only [v885827.w249014, this, Λ.w924319]
  have hf : ∀ j, Polynomial.aeval (w139685 j) (Polynomial.derivative (w733392.f l)) =
      C 3 * w139685 j ^ 2 + C 2 * C (-(1 + l)) * w139685 j + C l := by
    intro j
    simp only [w733392.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (w139685 j) (Polynomial.derivative (Λ.w249014 2)) =
      C 3 * w139685 j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * w139685 j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, w254759 0 (by decide), hf]
    simp [w325014, w672854, w619250, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, w254759 1 (by decide), hf]
    simp [w325014, w672854, w619250, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [w325014, w672854, w619250]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, w804841, hg]
    simp [w325014, w672854, w619250]

end Gen

lemma w799296 {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section w856894

variable {l : ℂ} {Λ : v885827 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma w516162 (v : Fin 4 → ℤ) (i : Fin 4) : w579783 v (w526532 i) = C (v i) * (C 2 * w328238 i) := by
  fin_cases i <;> simp [w579783, w517678, w526532, w799296, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma w550872 (v : Fin 4 → ℤ) (i : Fin 4) : w579783 v (w328238 i) = C (v i) * w001209 i := by
  fin_cases i <;> simp [w579783, w517678, w328238, w799296, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma w568766 (v : Fin 4 → ℤ) (j : Fin 9) : w579783 v (w084578 j) = 0 := by
  simp [w579783, w517678, w084578, w799296, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma w734461 (w : Fin 4 → ℂ) (i : Fin 4) : Λ.w269440 w (w139685 i) = w i • (2 * w491099 i) := by
  fin_cases i <;> simp [v885827.w269440, v885827.w175369, w139685, w799296, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma w859255 (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.w269440 w (w491099 i) = w i • Polynomial.aeval (w139685 i) (Polynomial.derivative (Λ.w249014 i)) := by
  fin_cases i <;> simp [v885827.w269440, v885827.w175369, w491099, w799296, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma w396567 (w : Fin 4 → ℂ) (c : ℂ) : Λ.w269440 w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end w856894

section w855840

variable {l : ℂ} {Λ : v885827 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma w187768 (a : ℤ) : ((a : w704041)) = C (a : ℂ) := (map_intCast (C : ℂ →+* w704041) a).symm

omit [NumberField K1] in
lemma w045150 (k : Fin 8) : w344779 ι l1 r (X (Sum.inl k)) = X k := by simp [w344779]

omit [NumberField K1] in
lemma w931322 (j : Fin 9) : w344779 ι l1 r (X (Sum.inr j)) = C (ι (w619250 l1 r j)) := by simp [w344779]

lemma w787337 (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma w924451 (a : ℤ) : w344779 ι l1 r (C a) = C (a : ℂ) := by
  rw [w344779, aeval_C, eq_intCast, w187768]

lemma w112863 (H : v724991 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    w344779 ι l1 r (w579783 v (X s)) = Λ.w269440 (fun i => (v i : ℂ)) (w344779 ι l1 r (X s)) := by
  rcases s with k | j
  · rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change w344779 ι l1 r (w579783 v (w526532 i)) = Λ.w269440 _ (w344779 ι l1 r (w526532 i))
      have hx : w344779 ι l1 r (w526532 i) = w139685 i := by simp [w344779, w526532, w139685]
      rw [w516162, hx, w734461]
      simp [w344779, w328238, w491099, smul_eq_C_mul, w924451]
    · change w344779 ι l1 r (w579783 v (w328238 i)) = Λ.w269440 _ (w344779 ι l1 r (w328238 i))
      have hy : w344779 ι l1 r (w328238 i) = w491099 i := by simp [w344779, w328238, w491099]
      rw [w550872, hy, w859255, w953538 H]
      simp [w344779, w001209, w526532, w084578, w139685, smul_eq_C_mul, w924451, map_ofNat]
      ring
  · change w344779 ι l1 r (w579783 v (w084578 j)) = Λ.w269440 _ (w344779 ι l1 r (w084578 j))
    have hz : w344779 ι l1 r (w084578 j) = C (ι (w619250 l1 r j)) := by simp [w344779, w084578]
    rw [w568766, map_zero, hz, w396567]

lemma w697915 (H : v724991 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : w254209) :
    w344779 ι l1 r (w579783 v P) = Λ.w269440 (fun i => (v i : ℂ)) (w344779 ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : w254209) = algebraMap ℤ w254209 a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, w924451, w396567]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, w112863 H v s]

lemma w024170 (H : v724991 Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : w254209) :
    w344779 ι l1 r ((⇑(w579783 v))^[k] P) = (⇑(Λ.w269440 (fun i => (v i : ℂ))))^[k] (w344779 ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w697915 H, ih]

def w247689 : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma w808239 (F : MvPolynomial (Fin 4) ℤ) :
    w344779 ι l1 r (rename w247689 F) = w843103 (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [w924451, w843103]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, w247689, w045150]
    simp [w843103]

lemma w978647 (P : w254209) :
    aeval Λ.v918797 (w344779 ι l1 r P) = aeval (Sum.elim Λ.v918797 (fun j => ι (w619250 l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w924451]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [w045150, aeval_X, aeval_X]; rfl
    · rw [w931322, aeval_C, aeval_X]; rfl

end w855840

section w960669

variable {l : ℂ} {Λ : v885827 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma w370534 (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma w928661 (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (w069397 L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [w370534 L w hw] at h
  simp only [w069397, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma w656374 (i : Fin 4) : Λ.w722624 i ∈ (Λ.w683382 i).lattice ∧ Λ.w722624 i / 2 ∉ (Λ.w683382 i).lattice := by
  fin_cases i <;>
    simp [v885827.w722624, v885827.w683382, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma w034989 (i : Fin 4) : Λ.v918797 (Fin.natAdd 4 i) = 0 := by
  simp only [v885827.v918797, v885827.v034202, Fin.addCases_right, v885827.v325544]
  rw [w370534 _ _ (w656374 i).1, zero_div]

lemma w780848 (i : Fin 4) : (Λ.w249014 i).eval (Λ.v918797 (Fin.castAdd 4 i)) = 0 := by
  simp only [v885827.v918797, v885827.v034202, Fin.addCases_left, v885827.v617636, v885827.w249014]
  exact w928661 _ _ _ (w656374 i).1 (w656374 i).2

def w976102 (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma w868811 (H : v724991 Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, w976102 s ∧ Λ.v918797 (Fin.castAdd 4 i) = ι (aeval (w619250 l1 r) s) := by
  have hr := w780848 (Λ := Λ) i
  set x := Λ.v918797 (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.w249014 i = w733392.f l := by
      have : Λ.w683382 i = Λ.L1 := by simp [v885827.w683382, hi]
      simp only [v885827.w249014, this, Λ.w924319]
    rw [hf] at hr
    simp only [w733392.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, w619250]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, w619250, H.hl]⟩
  · have hf : Λ.w249014 i = Λ.w249014 2 := by
      have h1 : Λ.w683382 i = Λ.L2 := by simp [v885827.w683382, hi]
      have h2 : Λ.w683382 2 = Λ.L2 := by simp [v885827.w683382]
      simp only [v885827.w249014, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, w619250]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, w619250]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, w619250]⟩

end w960669

section w101386

variable {l : ℂ} {Λ : v885827 l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def w569478 (Λ : v885827 l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma w410458 (a : ℕ) : Λ.w247127 + (a : ℂ) • Λ.w187560 = fun i => ((w569478 Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [v885827.w247127, v885827.w187560, v885827.w309980, w569478]

lemma w501264 {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem w718088 (H : v724991 Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, w976102 (lam s)) ∧
      w868153 Λ F a k = ι (aeval (w619250 l1 r) (bind₁ lam ((⇑(w579783 (w569478 Λ a)))^[k] (rename w247689 F)))) := by
  choose w996693 w829616 w107972 using w868811 H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases w996693 (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.v918797 (fun j => ι (w619250 l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (w619250 l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [w107972 i, w501264]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact w034989 i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases w787337 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact w829616 i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold w868153
    rw [w410458, ← w808239 (ι := ι) (l1 := l1) (r := r), ← w024170 H, w978647, w501264,
      aeval_bind₁]
    have e : Sum.elim Λ.v918797 (fun j => ι (w619250 l1 r j)) =
        fun s => aeval (fun j => ι (w619250 l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end w101386

end

end w733392.w556726.w221342
