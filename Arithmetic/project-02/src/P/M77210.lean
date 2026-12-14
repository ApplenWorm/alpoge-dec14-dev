import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w366073

variable {F E : Type} [Field F] [Field E] [Algebra F w687479] [Algebra E w687479]

def pull (h : w231743 F ≤ w231743 E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma w037788 (h : w231743 F ≤ w231743 E) (a : F) :
    algebraMap E w687479 (pull h a) = algebraMap F w687479 a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def v602423 (h : w231743 F ≤ w231743 E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E w687479).injective (by rw [w037788, map_one, map_one])
  map_mul' a b := (algebraMap E w687479).injective <| by
    rw [w037788, map_mul, map_mul, w037788, w037788]
  map_zero' := (algebraMap E w687479).injective (by rw [w037788, map_zero, map_zero])
  map_add' a b := (algebraMap E w687479).injective <| by
    rw [w037788, map_add, map_add, w037788, w037788]

lemma w122107 (h : w231743 F ≤ w231743 E) (a : F) : algebraMap E w687479 (v602423 h a) = algebraMap F w687479 a :=
  w037788 h a

end w366073

theorem w366073 : w487821 := by
  intro w686387 w734784 hPL w285542 w808183 hUp w351038 w647901 w694619 w251088 F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := w647901 F C
  obtain ⟨K, _, _, _, _, j, P, w859525, -, -, -, w775088⟩ := w694619 F C n z G hG
  obtain ⟨X, s, N₀, b, w934459⟩ := w808183 F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b w934459 hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E w687479]
      (C' : w285463 E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      v624124 p →
      ∃ j' : C'.field →+* K, (∀ y, P.v542217 E y ↔ y ∈ Set.range j') ∧
        w704062 E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, w433260 C' m h ↔ w704062 E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := w251088 F K C j w859525 n P w775088 E C' p hcomp hp
    have hFE : ∀ y, P.v542217 F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => w351038 E K C' j' hL' X m h (hFE _ w934459.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] w687479 := IsAlgClosed.lift
    let _ : Algebra E w687479 := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, w418219, w896376⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent w687479 f ∧
        Submodule.span w687479 (Set.range f) = X.R m 0 := by
      have : FiniteDimensional w687479 (X.R m 0) := w686387.w581873 w687479 K _
      let bs := Module.finBasis w687479 (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := w285542 N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, w512847⟩ := hA F K n P X s b f w934459 w418219 w896376
    obtain ⟨E, _, _, _, hFE, w459613⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', w618628, -⟩ := w512847 E hFE w459613 T
    let _ : Algebra F E := (w366073.v602423 hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := w734784 F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => w366073.w122107 hFE a) hp
    have w181343 : {y | P.v542217 E y} = Set.range j' := Set.ext hR'
    rw [w181343] at w618628
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ w483221 C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' w618628⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end w439130.w893729.w303889
