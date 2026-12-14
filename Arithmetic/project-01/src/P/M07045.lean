module
public import P.M69832
public import P.M31310

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w461549 (P : w466598 g M) (F : MvPolynomial P.v185394 ℤ) :
    aeval P.w763552 (w110843 ℚ F) = aeval P.w763552 F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [w110843]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem w592566 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem w407144 (P : w466598 g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.v185394 ℤ)
    (w477261 : ∀ F ∈ P.v714870, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.v185394 ℚ} (hQ : aeval P.w763552 Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => w110843 ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := w592566 Q
  have hzI : z ∈ P.v714870 := by
    refine RingHom.mem_ker.mpr ?_
    rw [← w461549, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := w477261 z hzI
  have hmem : w110843 ℚ (n • z) ∈ Ideal.span (Set.range fun j => w110843 ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (w110843 ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have w107972 : w110843 ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have w713276 : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * w110843 ℚ (n • z) := by
    rw [w107972, ← mul_assoc, ← C_mul, inv_mul_cancel₀ w713276, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def w157457 (P : w466598 g M) {m : ℕ} (f : Fin m → MvPolynomial P.v185394 ℤ)
    (σ₀ : w935068 g 2 → w935068 g M) : Ideal (MvPolynomial P.v185394 ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (w110843 ℚ (w440527 (η := P.η) σ₀)) fun j => w110843 ℚ (f j))

theorem w926003 {P : w466598 g M} {m : ℕ} (f : Fin m → MvPolynomial P.v185394 ℤ)
    (hf : ∀ j, f j ∈ P.v714870) (w477261 : ∀ F ∈ P.v714870, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : w935068 g 2 → w935068 g M) (n₂ : (w935068 g 2 → w935068 g M) → ℤ) :
    w496447 P σ₀ n₂ ↔ w908040 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → w908040 σ) ∧
      (w890875 M σ₀).1 ≠ 0 ∧ w692956 M n₂ ≠ 0 ∧
        ∀ x, w110843 ℚ (w875034 (η := P.η) n₂) * x ∈ w157457 P f σ₀ → x ∈ w157457 P f σ₀ := by
  have w142592 : ∀ Q : MvPolynomial P.v185394 ℚ, aeval P.w763552 Q ∈ P.ring := fun Q => by
    rw [w466598.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.v185394 ℚ →+* P.ring :=
    (aeval P.w763552 : MvPolynomial P.v185394 ℚ →ₐ[ℚ] w951984 g).toRingHom.codRestrict P.ring w142592 with w712321
  have w536362 : ∀ Q, (ψ Q : w951984 g) = aeval P.w763552 Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : w951984 g) ∈ (aeval P.w763552 : MvPolynomial P.v185394 ℚ →ₐ[ℚ] w951984 g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (w110843 ℚ (w440527 (η := P.η) σ₀)) : w951984 g) =
      algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 := by
    rw [w536362, w461549, P.w423736]
  have hc : (ψ (w110843 ℚ (w875034 (η := P.η) n₂)) : w951984 g) =
      algebraMap (w034115 g) (w951984 g) (w692956 M n₂) := by
    rw [w536362, w461549, P.w803989]
  set t := w110843 ℚ (w440527 (η := P.η) σ₀) with w709570
  set c := w110843 ℚ (w875034 (η := P.η) n₂) with w839225
  set I := w157457 P f σ₀ with w414730
  set J : Ideal P.ring := Ideal.span {ψ t} with w094489
  have w299284 : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => w110843 ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.v185394 ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with w340954
  have w925751 : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [w340954, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, w094489, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.w763552 z * aeval P.w763552 t = aeval P.w763552 x := congrArg Subtype.val hy
      have w441061 : x - z * t ∈ Ideal.span (Set.range fun j => w110843 ℚ (f j)) := by
        refine w407144 P f w477261 ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI w441061) (I.mul_mem_left z w299284)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (w110843 ℚ (f j)) = 0 :=
            Subtype.ext (by rw [w536362, w461549]; exact RingHom.mem_ker.mp (hf j))
          show ψ (w110843 ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have w684597 : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [w684597]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := w925751 a
      obtain ⟨y, rfl⟩ := w925751 b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have w264725 : (∀ x₁ x₂ : P.ring,
      (x₁ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w890875 M σ₀).1 →
      (x₂ : w951984 g) = algebraMap (w034115 g) (w951984 g) (w692956 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold w496447
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (w264725.trans hreg))))

end w439130.w611278.w808686
