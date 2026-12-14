module
public import P.M53251
public import P.M19226

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961.w560388.w846893.w425627

section w225906
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem w507040 {p : ℕ} {c : A}
    (w337249 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, w337249, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem w552459 (h : w279396 T) {c : A} (hc : c ≠ 0)
    (w337249 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra w578199
  obtain ⟨m, hm, w573381⟩ := w149235 (fun i => T^[i] f) w578199
  refine absurd (w569194 (v := fun i : Fin m => T^[i] f) (w516070 hf hp) fun i => ?_)
    (not_le.2 hm)
  refine w020735 (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← w507040 w337249]
  exact w040407 T h.smul w573381 _

theorem w891754 (h : w279396 T) {c : A} (hc : c ≠ 0)
    (w337249 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, w998494⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (w552459 h hc w337249 hf hp) g ?_))
  rw [w958239 fun i => h.w872175 f i, w998494]
  simp

end w225906

section w120220
variable (p : ℕ) [Fact p.Prime]

theorem w581453 (b : ℕ) (q : w669257 p) : w908460 p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [w908460, Polynomial.sum_C_index]

theorem w382094 (b : ℕ) :
    w908460 p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : w646443 p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [w908460, Polynomial.sum_X_index]

def w167095 (w431653 : w732475) (b : ℕ) : w101355 p →+ w101355 p :=
  AddMonoidHom.mk' (w908460 p b) fun f g => (w431653 p 0 b 0 f g).2.2.2

theorem w217225 (w431653 : w732475) (b : ℕ) : w279396 (w167095 p w431653 b) where
  mul f g := by
    change w908460 p b (f * g) = f * w908460 p b g + g * w908460 p b f
    rw [(w431653 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, w581453 p b q⟩
  var := ⟨_, w382094 p b⟩

end w120220

theorem w835523 (w922885 : w567037) (w431653 : w732475) : w516981 := by
  intro p _ b T Q w055743 w539633 hQ hT w337249
  subst hT
  haveI : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  haveI : CharP (w669257 p) p := charP_of_injective_algebraMap (algebraMap (w646443 p) (w669257 p)).injective p
  have hb : (b : w646443 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (w646443 p) p]
    exact fun h => absurd (Nat.le_of_dvd w055743 h) (not_le.2 w539633)
  have hc : (MvPolynomial.C (b : w646443 p) * MvPolynomial.X 1 ^ p : w669257 p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact w891754 (w217225 p w431653 b) hc (w922885 p b) hQ w337249

end w439130.v447140.w851393
