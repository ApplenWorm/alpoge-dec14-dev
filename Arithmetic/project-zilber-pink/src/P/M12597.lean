import P.M09462
import P.M06449
import P.M63766
import P.M02019
import P.M76228

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.w788649
open MvPolynomial w693945 K K.w891315
open w060607 (w758391 w430289 w924825 w722621)
open scoped Classical
variable {R : ℕ} (b : w524132 R)
include b
theorem w719968 {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : w123946 R p.gen) {a : E} (h : w123946 R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have w191004 : ∀ j, w060607.w857491^[4] (A j R) ≤ A (j + 1) R := fun j => (w060607.w461592 (w641148 b)).trans_eq w160126.symm
  have a1 := w924825 (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : w123946 (A 2 R) (a * p.basis i) := w758391 (w722621 (w758391 h (v381367 le_rfl)) (w758391 a1 (w191004 0)) (w220534 b (by norm_num))) (w191004 1)
  have a3 : w123946 (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    w758391 (w430289 (v381367 ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => w174985 ι.toRingHom a2) (w191004 2)
  obtain ⟨u, v⟩ := (w085240 _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (v665522 b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (w249014 b le_rfl)) (up le_rfl))))
theorem gen (id : w660895) (fl : w663842) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : w671894 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | w117227 (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (w060607.w831394 q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (v749107 s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, w691979, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, w617143, w020316, w209388, -, w574720⟩ := fl _ {z | w123946 (A 9 R) z} (w641148 b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => w209388.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← w209388] at w574720
  let p := IntermediateField.adjoin.powerBasis (w020316.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y w223984 y2 using fun i a => w719968 (w641148 (w641148 b)) p w574720.1 (w661304 (algebraMap _ ℂ) w617143) (a := ⟨_, m a⟩)
    (w661304 (algebraMap _ ℂ) (w758391 (g2.2 a) (v381367 le_rfl))) i
  have w253539 : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := w033404 s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (w253539 i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [w253539, show A 15 R = A 5 (A 1 (A 9 R)) by rw [w400815, w400815]]
  exact w223984 i a

end w399838.w788649
