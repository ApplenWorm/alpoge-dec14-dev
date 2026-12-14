import P.M87436
noncomputable section
namespace w439130.w618655
namespace w415147
open MvPolynomial V.w052580 w824234

theorem w772712 (E : List v107705) (x x' : ℕ → ℂ) (h : w694117 x x') (hs : v922859 E x) : v922859 E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, w675895] using hy)
  exact ⟨y', by simpa only [e₂, w675895] using hy'⟩

theorem w474396 (E : List v107705) (x : ℕ → ℂ) (hs : v922859 E x) : ∃ y, (∀ c ∈ E, c.val (w392675 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, w675895] using hy)
  refine ⟨y', by simpa only [e, w675895] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def v156606 : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def v324270 (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename v156606 p)

theorem w314606 {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (v324270 p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (v189870 t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [v324270, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [v324270] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [v324270] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [v156606, optionEquivLeft_X_none, v189870]
    | succ n => simp [v156606, optionEquivLeft_X_some, v189870]

def w715738 (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem w962409 (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (w715738 x) r : IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, w715738]

theorem w779153 (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((v324270 p).map (aeval (R := ℤ) (w715738 x)).toRingHom) = aeval (v189870 t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← w314606]
  congr 1
  ext r <;> simp [w715738]

theorem w338231 (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (v189870 t x) p = 0 ↔ ∀ k, aeval x ((v324270 p).coeff k) = 0 := by
  rw [← w779153]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w962409,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (v324270 p).map (aeval (R := ℤ) (w715738 x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w962409, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem w878472 (x x' : ℕ → ℂ) (t t' : ℂ) (h : w694117 x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : w694117 (v189870 t x) (v189870 t' x') := by
  intro p
  rw [w338231 x t ht, w338231 x' t' ht']
  exact forall_congr' fun k => h _

end w415147
end w439130.w618655
