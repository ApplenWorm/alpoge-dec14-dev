import P.M96979
import P.M36025
import P.M14735
import P.M36957
import P.M76948
import P.M66711
import P.M09199
import P.M49642
import P.M53215

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem w750255 [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem w361913 [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (v436134 T) L := b.isAlgebraic_field
  have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem w780677 (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem w498371 {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (w059768 x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (w059768 x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem w949102 {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ w455416 T) {a : L} (ha : a ∈ w455416 x) : ∃ k, N ^ k * a ∈ w455416 T := by
  obtain ⟨p, hp, e⟩ := w925199.1 ha
  obtain ⟨q, w087246, w105579, w358612, w862949⟩ := w498371 hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, w691011 w087246 (fun k => ?_) w358612⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [w862949 k c]
    exact mul_mem (w780677 _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (w105579 ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [w087246.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem w930654 {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ w377109 T) : w455416 x ≤ w377109 T :=
  fun _ ha => w160371.2 fun O h1 h2 => w034976.1 ha O fun i => w160371.1 (h i) O h1 h2
theorem w363638 [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ w455416 x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((w912447 (algebraMap ℚ L)).2 fun O c => w034976.1 ha O fun i => (w912447 _).1 (h i).isIntegral O c)
theorem w827350 [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : w377109 T →+* ℂ}
    (h : v827334 S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : w418758 f Y (2 ^ Y)) :
    w357067 T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨w780677 _ (fun c => (h.hs (e c)).1) (w172155.v527400 _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => w810138.w527224.I.w018520 h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => w810138.w527224.I.w995734 h φ h1 h2 (e c)
  rw [v939105 φ (pow_mem (natCast_mem _ N) _) (w713358 _ a1 f), v855644 φ (natCast_mem _ N), w921950 φ a1, v009364,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem w332486 [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[v436134 T] L) (E : IntermediateField (v436134 T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (v436134 T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (w059768 x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (w059768 x))
  have w674330 := RingHom.kerLift_injective (w059768 x)
  have w399631 := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (w059768 x)) (f := w059768 x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift w674330, fun P => IsFractionRing.lift_algebraMap w674330 _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift w399631, fun P => IsFractionRing.lift_algebraMap w399631 _⟩
  have hK : ∀ y : v436134 T, (y : L) ∈ α.fieldRange := fun y => w750255 _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := w632775.ext F L L α β (fun a => (w912447 α).2 fun O c => (w912447 (algebraMap (v436134 T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have w694113 : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => w750255 (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨w694113 P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((w694113 P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (w059768 x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : w063846} {C : D.v410370} {ζ : ℂ} {m m₀ l Y : ℕ} {I : v167553 C m} {Λ : w046264 C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : w892023 Λ L} {ξ : Fin m → L}
theorem w057925 (z : w182391 C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  w750255 ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem v485831 (ok : G.v364617 I ξ) : ∃ p, w153745 p Y ∧ ∀ j a, p.eval₂ (w059768 fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, w838305, w862646⟩ := ok.1.2 j
  have e : G.j.comp (w059768 fun c => ξ (I.u j c)) = w059768 (v343061 (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [w059768] using w862646 c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 w838305 a
theorem w213857 (ok : G.v364617 I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ w455416 ξ := by
  obtain ⟨p, s, e⟩ := v485831 ok
  exact w034976.2 fun O h => w034976.1 (w925199.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem w689609 {x : Bool → w295602 D.n ℝ} {S : Fin m → ℂ} (h : w588642 I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ w455416 S :=
  w213857 (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem w213322 (w606828 : w334258) (z : w182391 C ζ) (ok : G.v364617 I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.w731930 g (G.U j) a) := by
  obtain ⟨x1, w838305, w862646⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := w606828 D C ζ z s I.c₀ _ x1 _ x1 w838305 e fun c => by rw [← w862646 c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.w670872 s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, w046264.w731930, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem w761815 {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem w259692 {y : w295602 D.n ℝ} {A B : ℝ} (h : v721114 D y A) (e : A ≤ B) : v721114 D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end w581521.H.U
