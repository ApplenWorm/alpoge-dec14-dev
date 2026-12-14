module
public import P.M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w460478
open w357961 w883580.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w128805 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* w637941 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : w778835 D N) :
    ι (w136914 b x) = ∑ c, ZMod.castHom hPN (w637941 P) (x c) * ι (b c) := by
  simp only [w136914, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem w281101 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* w637941 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : w778835 D N) :
    ι (w136914 b (x + y)) = ι (w136914 b x) + ι (w136914 b y) := by
  rw [w128805 b ι hPN, w128805 b ι hPN, w128805 b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem w781471 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* w637941 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : w778835 D N) (t : O) :
    ι (w136914 b (w251105 b x t)) = ι (w136914 b x) + ι t := by
  rw [w251105, w281101 b ι hPN]
  congr 1
  rw [w128805 b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [w909024, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem w820844 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* w637941 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : w778835 D N => Ideal.Quotient.mk (RingHom.ker ι) (w136914 b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨w251105 b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (w136914 b (w251105 b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, w781471 b ι hPN, sub_eq_zero]
  simp [w136914]

theorem w531099 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* w637941 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : w778835 D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (w136914 b x) := by
  classical
  let f : w778835 D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (w136914 b x)
      map_zero' := by simp [w136914]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (w136914 b (x + y)) = Ideal.Quotient.mk _ (w136914 b x) + Ideal.Quotient.mk _ (w136914 b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          w281101 b ι hPN, sub_self] }
  have hf : Function.Surjective f := w820844 b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end w883580.Field.w460478
