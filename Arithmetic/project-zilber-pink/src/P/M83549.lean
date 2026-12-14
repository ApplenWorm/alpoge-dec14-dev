import Mathlib
import P.M71291

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open Matrix w581521.w397618 w581521.w397618.w534253

theorem w647389 {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem w381743 {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem w513463 {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem w313263 {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem w803756 {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
    (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) (hc : ∃ n, ¬ (p : ℤ) ∣ P.coeff n) :
    IsAlgebraic (ZMod p) c := by
  refine ⟨P.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc
    intro h0
    apply hn
    have h1 := congrArg (fun q => Polynomial.coeff q n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  · rw [w313263]; exact hP

theorem w589615 (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hP : P.IsPrimitive) :
    ∃ n, ¬ (p : ℤ) ∣ P.coeff n := by
  by_contra w264725
  push Not at w264725
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 w264725
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem w202784 {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (w508236 : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ w508236)
    (a : Subring.closure G) : f a ∈ w508236 := by
  have hle : Subring.closure G ≤ (w508236.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem w179058 {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra w713276
  have w380773 : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have w592256 : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := w380773.isTranscendenceBasis_of_trdeg_le_of_finite w592256
  have := hB.isAlgebraic
  have w067769 : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := w067769.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero w713276)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have w307765 := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, w307765]

theorem w588877 (b : w340002) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 h

section w719260
variable {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ)

theorem w120742 (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.v657442 V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : w340002), ?_, ?_⟩
  · simpa using hp
  · simp

theorem w867042 (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.v657442 V ⊤)] (u : T.R) (hu : u ∈ T.w220534 V K') (w598513 : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.v657442 V ⊤) ⟨u, w598513⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := w588877 b
  have w446130 : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine w803756 p _ P.primPart ?_ (w589615 p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap w340002 T.R b, w598513⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap w340002 T.R b, w598513⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap w340002 T.R b, w598513⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap w340002 T.R b) P.primPart :=
          w381743 (m.A V ⊤).subtype (⟨algebraMap w340002 T.R b, w598513⟩ : m.A V ⊤) P.primPart
      _ = algebraMap w340002 T.R (Polynomial.aeval b P.primPart) := (w381743 (algebraMap w340002 T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [w446130]
  rw [← w381743 (Ideal.Quotient.mk (m.v657442 V ⊤)) _ P.primPart, e2, map_zero]

theorem w680468 : w802107 := by
  intro T m V p w779249 L _ χ y I hy w217862 hind a ha
  obtain ⟨hp, K, π, s, -, w926297⟩ := w779249
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.v657442 V ⊤).IsPrime := w926297.w844389
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.v657442 V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.v657442 V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (w120742 m V p w926297.w420516.1)
  haveI : CharP (m.A V ⊤ ⧸ m.v657442 V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.v657442 V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.v657442 V ⊤)
  let w331863 : m.A V ⊤ ⧸ m.v657442 V ⊤ →+* L := Ideal.Quotient.lift (m.v657442 V ⊤) χ w217862
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.w220534 V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := w926297.w853816.2.1
  have w338755 : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (w338755 i))
  have hcst : ∀ u, u ∈ T.w220534 V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have w058658 : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let w698452 : Fin (T.n + 1) → m.A V ⊤ ⧸ m.v657442 V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range w698452)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.v657442 V ⊤)
  have w482575 : ∀ K' u (hu : u ∈ T.w220534 V K') (w598513 : u ∈ m.A V ⊤), q ⟨u, w598513⟩ ∈ C := by
    intro K' u hu w598513
    show IsAlgebraic S₀ _
    exact (w867042 m V K' p u hu w598513).extendScalars (algebraMap (ZMod p) S₀).injective
  have w266430 : ∀ a₀ : A₀, q (Subring.inclusion w058658 a₀) ∈ C := by
    intro a₀
    refine w202784 _ (q.comp (Subring.inclusion w058658)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact w482575 K g hg (w058658 (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨w698452 j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, w338755 i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion w058658)).codRestrict C w266430
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, w338755 i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.v657442 V ⊤)).comp ψ = q.comp (Subring.inclusion w058658) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion w058658) ⟨m.z i, w338755 i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion w058658) (m.A V ⊤).subtype ⟨m.z i, w338755 i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion w058658) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.v657442 V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have w814170 : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.v657442 V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine w202784 ((T.w220534 V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact w482575 ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := w814170
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.v657442 V ⊤ := fun b => q (y b)
  have w105903 : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      w331863 (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : w331863 (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [w513463 p yb P]
      exact (congrArg w331863 (w647389 q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have w157548 := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (w157548 μ)
  have h0 := w179058 p w331863 w698452 yb w814170 w105903 (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end w719260

end w581521.v169275
