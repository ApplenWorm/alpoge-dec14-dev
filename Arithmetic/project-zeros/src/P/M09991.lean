module

public import P.M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [NumberField L] [IsGalois ℚ L] in
theorem w424151 (K : Type) [Field K] {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 L)) :
    LinearIndependent K (fun f : 𝓞 L →+* K => fun j => f (b j)) := by
  let ψ : (ι → K) →ₗ[K] (𝓞 L → K) :=
    LinearMap.pi (fun a => ∑ j, (((b.repr a j : ℤ) : K)) • (LinearMap.proj j : (ι → K) →ₗ[K] K))
  have hψ : ∀ (v : ι → K) (a : 𝓞 L), ψ v a = ∑ j, ((b.repr a j : ℤ) : K) * v j := by
    intro v a
    simp [ψ]
  have hcomp : (ψ ∘ fun f : 𝓞 L →+* K => fun j => f (b j)) =
      (fun g : 𝓞 L →* K => (g : 𝓞 L → K)) ∘ fun f : 𝓞 L →+* K => f.toMonoidHom := by
    funext f a
    rw [Function.comp_apply, hψ]
    show ∑ j, ((b.repr a j : ℤ) : K) * f (b j) = f a
    conv_rhs => rw [← b.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  refine LinearIndependent.of_comp ψ ?_
  rw [hcomp]
  exact (linearIndependent_monoidHom (𝓞 L) K).comp _ fun f g h => RingHom.ext fun x => DFunLike.congr_fun h x

theorem w204227 (K : Type) [Field K] :
    Finite (𝓞 L →+* K) ∧ Nat.card (𝓞 L →+* K) ≤ Module.finrank ℚ L := by
  let b := Module.Free.chooseBasis ℤ (𝓞 L)
  have hli := w424151 (L := L) K b
  have hle := hli.cardinalMk_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_chooseBasisIndex,
    NumberField.RingOfIntegers.rank] at hle
  have hfin : Finite (𝓞 L →+* K) :=
    Cardinal.lt_aleph0_iff_finite.mp (hle.trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨hfin, ?_⟩
  let _ := Fintype.ofFinite (𝓞 L →+* K)
  rw [Nat.card_eq_fintype_card]
  have := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_chooseBasisIndex,
    NumberField.RingOfIntegers.rank] at this

omit [IsGalois ℚ L] in
theorem w035116 (M : ℕ) [Fintype {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}] :
    Fintype.card {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M} ≤ M := by
  have h := Fintype.card_le_of_injective
    (fun P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M} =>
      (⟨(P.1 : ℕ) - 1, by have := P.1.2.two_le; have := P.2.2; omega⟩ : Fin M)) (by
      intro P Q hPQ
      have h1 : (P.1 : ℕ) - 1 = (Q.1 : ℕ) - 1 := congrArg Fin.val hPQ
      have h2 := P.1.2.two_le
      have h3 := Q.1.2.two_le
      exact Subtype.ext (Subtype.ext (by omega)))
  simpa using h

def w488686 (M : ℕ) : {p : v921748 L // (p.1.P : ℕ) ≤ M} ≃
    Σ P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}, (𝓞 L →+* w637941 P.1) where
  toFun p := ⟨⟨p.1.1.P, p.1.2, p.2⟩, p.1.1.ι⟩
  invFun q := ⟨⟨⟨q.1.1, q.2⟩, q.1.2.1⟩, q.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem w831749 (M : ℕ) : ∃ s : Finset (v921748 L), (∀ p : v921748 L, p ∈ s ↔ (p.1.P : ℕ) ≤ M) ∧
    (s.card : ℝ) ≤ Module.finrank ℚ L * M := by
  classical
  have hB : Finite {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M} :=
    Finite.of_injective (fun P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M} =>
      (⟨(P.1 : ℕ), Nat.lt_succ_of_le P.2.2⟩ : Fin (M + 1)))
      (fun P Q h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
  have hF : ∀ P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}, Finite (𝓞 L →+* w637941 P.1) :=
    fun P => (w204227 (L := L) (w637941 P.1)).1
  let _ := Fintype.ofFinite {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}
  let _ : ∀ P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}, Fintype (𝓞 L →+* w637941 P.1) :=
    fun P => Fintype.ofFinite _
  let _ : Fintype {p : v921748 L // (p.1.P : ℕ) ≤ M} := Fintype.ofEquiv _ (w488686 M).symm
  refine ⟨(Finset.univ : Finset {p : v921748 L // (p.1.P : ℕ) ≤ M}).map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro p
    simp
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_congr (w488686 M), Fintype.card_sigma]
    have hsum : ∑ P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}, Fintype.card (𝓞 L →+* w637941 P.1) ≤
        Module.finrank ℚ L * M := by
      calc ∑ P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}, Fintype.card (𝓞 L →+* w637941 P.1)
          ≤ ∑ _P : {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M}, Module.finrank ℚ L :=
            Finset.sum_le_sum fun P _ => by
              rw [← Nat.card_eq_fintype_card]
              exact (w204227 (L := L) (w637941 P.1)).2
        _ = Fintype.card {P : Nat.Primes // w767388 L P ∧ (P : ℕ) ≤ M} * Module.finrank ℚ L := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ M * Module.finrank ℚ L := Nat.mul_le_mul_right _ (w035116 M)
        _ = Module.finrank ℚ L * M := Nat.mul_comm _ _
    exact_mod_cast hsum

theorem w320291 (h : v166225 L) : Fintype.card h.D = Fintype.card (L ≃ₐ[ℚ] L) := by
  rw [← Module.finrank_eq_card_basis h.ω, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

end w920300.w953319
