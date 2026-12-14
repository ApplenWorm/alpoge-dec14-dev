module
public import P.M27540
public import P.M68072
public import P.M80329
public import P.M18057
public import P.M22305
public import P.M72738
public import P.M92575
public import P.M39982
public import P.M30984
public import P.M61821
public import P.M94311

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755
open w357961 w357961.w560388 w357961.w080701 w920300.w296662
namespace w279704

section Witt
variable {A : Type} [CommRing A]

private def w248880 (A : Type) [CommRing A] : w335606 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem w349998 (t : A) : w248880 A (w059037 t) = t := by simp [w248880, w059037]

private theorem w086175 {B : Type} [AddCommGroup B] (f g : w335606 A →+ B) (h : ∀ t, f (w059037 t) = g (w059037 t))
    (χ : w335606 A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def w270116 (A : Type) [CommRing A] : A →+ w335606 A ⧸ w001567 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (w059037 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact w637632 s t

private theorem w346575 {χ : w335606 A} (h : w248880 A χ = 0) : χ ∈ w001567 A := by
  have key : Ideal.Quotient.mk (w001567 A) χ = w270116 A (w248880 A χ) :=
    w086175 (Ideal.Quotient.mk (w001567 A) : w335606 A →+ w335606 A ⧸ w001567 A)
      ((w270116 A).comp (w248880 A : w335606 A →+ A)) (fun t => by
        change Ideal.Quotient.mk (w001567 A) (w059037 t) = w270116 A (w248880 A (w059037 t))
        rw [w349998]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem w964676 : (p : w335606 A) ∈ w001567 A :=
  w346575 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem w941369 : w001567 A ≤ w001567 A * w001567 A ⊔ Ideal.span {(p : w335606 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (w059037 a) (w059037 b)
  obtain ⟨v, w573381⟩ := exists_add_pow_prime_eq hp (v463679 a b) (w059037 (a + b))
  have hsum : v463679 a b + w059037 (a + b) = w059037 a + w059037 b := by rw [v463679, sub_add_cancel]
  have key : v463679 (frobenius A p a) (frobenius A p b) =
      v463679 a b ^ p + p * (v463679 a b * w059037 (a + b) * v - w059037 a * w059037 b * u) := by
    rw [v463679, ← map_add]
    simp only [frobenius_def, w382294]
    rw [hsum] at w573381
    linear_combination w573381 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (w637632 a b) p)

private theorem w099209 (n : ℕ) : w001567 A ≤ w001567 A ^ n ⊔ Ideal.span {(p : w335606 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (w941369 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem w461552 (χ : w335606 A) : (v384309 p A χ).coeff 0 = w248880 A χ :=
  w086175 ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (v384309 p A : w335606 A →+ WittVector p A)) (w248880 A : w335606 A →+ A) (fun t => by
      change (v384309 p A (w059037 t)).coeff 0 = w248880 A (w059037 t)
      rw [w193812, w349998, WittVector.teichmuller_coeff_zero]) χ

private theorem w201965 {n : ℕ} {χ : w335606 A} (h : χ ∈ w001567 A ^ n) :
    (p : WittVector p A) ^ n ∣ v384309 p A χ := by
  have h₁ : (w001567 A).map (v384309 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, w461552]
    simp [v463679, w349998]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem w885865 {n : ℕ} {χ : w335606 A} (h : (p : WittVector p A) ^ n ∣ v384309 p A χ) :
    χ ∈ w001567 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ w001567 A := by
      refine w346575 ?_
      rw [← w461552 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (w099209 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (w201965 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : v384309 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (w964676 p)

end Witt

end w279704
end w920300.w296662.w565755
