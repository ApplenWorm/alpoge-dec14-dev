module
public import P.M93498

@[expose] public section

noncomputable section
namespace w439130
namespace w761056
open w357961 Polynomial

section Witt
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem w675745 (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]

variable [PerfectRing k p]

theorem w107084 (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (w675745 p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (w675745 p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)

omit [PerfectRing k p] in
theorem w992529 (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

omit [PerfectRing k p] in
theorem w315476 (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  have h0 : ∀ i < n, (x - y).coeff i = 0 ↔ (x - y).coeff i = (0 : WittVector p k).coeff i := by
    intro i _; simp
  rw [← w992529 p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    w992529 p n (x - y) 0]
  simp

theorem w878594 (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact w107084 p n x

theorem w439404 (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, w878594, w315476]

theorem v452909 : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (w439404 p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [w439404]
    intro i hi
    exact ((w439404 p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm

end Witt

end w761056

open w357961 w761056 in
theorem w545367 : w641066 := by
  intro p _ f a w295639 w432456 w197245
  haveI : CharP (w080701.w702044 p) p := inferInstance
  haveI : PerfectRing (w080701.w702044 p) p := inferInstance
  haveI := v452909 p (k := w080701.w702044 p)
  haveI := IsAdicComplete.henselianRing (WittVector p (w080701.w702044 p)) (Ideal.span {(p : WittVector p (w080701.w702044 p))})
  have c0 : ∀ x : WittVector p (w080701.w702044 p), ∀ g : Polynomial ℤ,
      (Polynomial.aeval x g).coeff 0 = Polynomial.aeval (x.coeff 0) g := by
    intro x g
    have := Polynomial.hom_eval₂ g (algebraMap ℤ (WittVector p (w080701.w702044 p)))
      (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) x
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    convert this using 2
    all_goals first | rfl | exact RingHom.ext_int _ _
  have h1 : ∀ z : WittVector p (w080701.w702044 p), z ∈ Ideal.span {(p : WittVector p (w080701.w702044 p))} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p (w080701.w702044 p)), w107084]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  set F := f.map (algebraMap ℤ (WittVector p (w080701.w702044 p))) with hF
  obtain ⟨α, w999269, hα⟩ := HenselianRing.is_henselian F (w295639.map _) (WittVector.teichmuller p a) (by
      rw [h1, hF, Polynomial.eval_map_algebraMap, c0, WittVector.teichmuller_coeff_zero]
      exact w432456) (by
      rw [hF, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero]
      exact w197245)
  refine ⟨α, ?_, ?_⟩
  · have := w999269
    rwa [Polynomial.IsRoot, hF, Polynomial.eval_map_algebraMap] at this
  · have := (w315476 p 1 α (WittVector.teichmuller p a)).1 (fun i hi => by
      rw [Nat.lt_one_iff.mp hi]; exact (h1 _).1 hα) 0 Nat.one_pos
    rw [this, WittVector.teichmuller_coeff_zero]

end w439130
