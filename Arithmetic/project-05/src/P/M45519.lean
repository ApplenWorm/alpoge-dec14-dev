module
public import P.M37235
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

section w206673
variable {e : ℕ} {ι τ E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

private theorem w760550 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w206673.mono {e' : ℕ} {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : w206673 e W T w) (he : e' ≤ e) :
    w206673 e' W T w :=
  ⟨h.1, fun hx => h.2 (hx.mono he)⟩

theorem w645572 [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (hs : w309589 E W w)
    (hind : AlgebraicIndependent E fun t : T => W t)
    (h : ∀ H : MvPolynomial ι ℤ, v992012 e H → aeval W H ≠ 0 → aeval w H ≠ 0) : w206673 e W T w := by
  refine ⟨hs, ?_⟩
  rintro ⟨H, w152520, w954584, w387121⟩
  refine h (rename Subtype.val H) (w954584.rename _) ?_ ?_
  · rw [aeval_rename]
    intro h0
    apply w152520
    have h1 : aeval (fun t : T => W t) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := algebraicIndependent_iff.1 hind _ h1
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h2, map_zero])
  · rw [aeval_rename]; exact w387121

theorem w309589.w760784 {W : ι → Ω} {w : ι → E} (hs : w309589 E W w) (B : MvPolynomial ι E)
    (hB : aeval w B ≠ 0) :
    w309589 E (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (fun o : Option ι => o.elim (aeval w B)⁻¹ w) := by
  classical
  have hB' : aeval W B ≠ 0 := fun h0 => hB (hs B h0)
  intro Q hQ
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft E ι Q := ⟨_, rfl⟩
  have key : ∀ {A : Type} [Field A] [Algebra E A] (v : ι → A), aeval v B ≠ 0 →
      aeval (fun o : Option ι => o.elim (aeval v B)⁻¹ v) Q * aeval v B ^ p.natDegree =
        aeval v (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * B ^ (p.natDegree - i)) := by
    intro A _ _ v w573381
    rw [w760550, ← hp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have w999028 : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow]
    change aeval v (p.coeff i) * ((aeval v) B)⁻¹ ^ i * (aeval v) B ^ p.natDegree = _
    rw [mul_assoc, inv_pow, pow_sub₀ _ w573381 w999028, mul_comm (_⁻¹)]
  have h1 := key W hB'
  rw [hQ, zero_mul] at h1
  have h2 := key w hB
  rw [hs _ h1.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB)

theorem w250915 [CharZero E] {W : ι → Ω} {w : ι → E} (hs : w309589 E W w) (j : τ → ι)
    (hind : AlgebraicIndependent E (W ∘ j)) (hw : ¬ w536890 e (w ∘ j)) (A : MvPolynomial ι E)
    (hA : w854558 e (W ∘ j) (aeval W A)) (h0 : aeval W A ≠ 0) : aeval w A ≠ 0 := by
  classical
  intro w088162
  obtain ⟨H, w152520, w954584, w387121⟩ := hA
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => w152520 ((optionEquivLeft ℤ τ).injective (by rw [← hp, h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have w190203 : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have hqa : q.eval₂ (aeval (W ∘ j)).toRingHom (aeval W A) = 0 := by
    rw [w760550, ← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at w387121
    exact (mul_eq_zero.1 w387121).resolve_left (pow_ne_zero _ h0)
  have key : ∀ {B : Type} [CommRing B] [Algebra E B] (v : ι → B),
      aeval v ((q.map ((MvPolynomial.map (algebraMap ℤ E)).comp (rename j).toRingHom)).eval A) =
        q.eval₂ (aeval (v ∘ j)).toRingHom (aeval v A) := by
    intro B _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := hs _ ((key W).trans hqa)
  rw [key, w088162, Polynomial.eval₂_at_zero, w190203] at h1
  refine hw ⟨p.trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 hp0, ?_, h1⟩
  rw [Polynomial.trailingCoeff, hp]
  exact w954584.w668931 _

theorem w206673.w765690 [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : w206673 e W T w)
    (hind : AlgebraicIndependent E fun t : T => W t) {a : Ω} (A B : MvPolynomial ι E) (hB : aeval w B ≠ 0)
    (ha : a * aeval W B = aeval W A) (hsize : w854558 e (fun t : T => W t) a) (h0 : a ≠ 0) :
    aeval w A ≠ 0 := by
  have hB' : aeval W B ≠ 0 := fun h0 => hB (h.1 B h0)
  have w000881 : ∀ {F : Type} [Field F] [Algebra E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (X none * rename some A) = u * aeval v A := by
    intro F _ _ v u
    rw [map_mul, aeval_X, aeval_rename]
    rfl
  have ha' : aeval (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (X none * rename some A) = a := by
    rw [w000881, ← ha]
    field_simp
  have key := w250915 (h.1.w760784 B hB) (fun t : T => some (t : ι)) hind h.2
    (X none * rename some A) (by rw [ha']; exact hsize) (by rw [ha']; exact h0)
  exact fun hA => key (by rw [w000881, hA, mul_zero])

end w206673

theorem w943134.mono {g g' : ℕ} {E : Type} [Field E] {V : Finset E} (h : w943134 g V) (hg : g ≤ g') :
    w943134 g' V :=
  ⟨h.1.trans hg, fun t ht => (h.2 t ht).mono hg⟩

theorem w943134.v005054 {g g' : ℕ} {E : Type} [Field E] [DecidableEq E] {V V' : Finset E} (h : w943134 g V)
    (h' : w943134 g' V') : w943134 (g + g') (V ∪ V') := by
  refine ⟨(Finset.card_union_le V V').trans (Nat.add_le_add h.1 h'.1), fun t ht => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (h.2 t ht).mono (Nat.le_add_right g g')
  · exact (h'.2 t ht).mono (Nat.le_add_left g' g)

namespace w192698

theorem w534570.mono {S : w192698} {g g' : ℕ} {θ : S.k} (h : S.w534570 g θ) (hg : g ≤ g') : S.w534570 g' θ := by
  obtain ⟨hι, hD, hL⟩ := h
  obtain ⟨h1, ⟨μ, hμ, hb, hz⟩, h3, h4, h5, w911673, h7, w376869⟩ := hD
  refine ⟨hι, ⟨h1, ⟨μ, hμ, hb.mono hg, hz⟩, h3.trans hg, h4.trans hg, h5.trans hg, w911673.trans hg, fun i => ?_,
    fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := w376869 a b l; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hL j l; exact ⟨q, hq.mono hg, e⟩

theorem w470033.mono {S : w192698} {g g' : ℕ} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {δ : S.G.v294081 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (h : S.w470033 g δ o b T) (hg : g ≤ g') : S.w470033 g' δ o b T :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).mono hg⟩

theorem v214945.mono {S : w192698} {g g' : ℕ} {θ : S.k} (h : S.v214945 g θ) (hg : g ≤ g') : S.v214945 g' θ := by
  obtain ⟨hS, hΛ, K₀, w674330, w399631, w514551, w532452, Z, w737203, ζ, T₀, w512847, hloc⟩ := h
  exact ⟨hS.mono hg, hΛ, K₀, w674330, w399631, w514551, w532452, Z, w737203, ζ, T₀, w512847.mono hg, hloc⟩

def w101886.mono {S : w192698} {g g' : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (Ψ : S.w101886 g P o ξ T) (hg : g ≤ g') : S.w101886 g' P o ξ T where
  H := Ψ.H
  Q := Ψ.Q
  η := Ψ.η
  p := Ψ.p
  lam := Ψ.lam
  n := Ψ.n
  V := Ψ.V
  sized := Ψ.sized.mono hg
  basis := Ψ.basis
  w994966 := ⟨Ψ.w994966.1, Ψ.w994966.2.1, fun l => (Ψ.w994966.2.2 l).mono hg⟩
  w535131 := Ψ.w535131
  w736259 := by obtain ⟨o', b, T', h⟩ := Ψ.w736259; exact ⟨o', b, T', h.mono hg⟩
  le := Ψ.le
  w133838 := Ψ.w133838
  index := ⟨Ψ.index.1, Ψ.index.2.1.trans hg, Ψ.index.2.2⟩
  constants := ⟨Ψ.constants.1.mono hg, Ψ.constants.2.1.trans hg, Ψ.constants.2.2⟩
  frame := Ψ.frame
  w061424 := Ψ.w061424
  w295041 := Ψ.w295041

end w192698
end w387988.w430892
