module
public import P.M28137
public import P.M62496
import P.M42112
import P.M21505

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure w190906 {A : Type} [CommRing A] (T : v129527 A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : w300491 p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def w322549 (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : v129527 A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, w731930 p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : v129527 A dep}

theorem w190906.w445809 (h : w190906 p T) (I : v174850 dep) : D p A I T = C (T.coeff I) * T := by
  exact w769929.w970369 (h.add _) I

theorem w190906.v681293 (K : Type) [CommRing K] [Algebra K A] (h : w190906 p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ w322549 p K T w) (hy : y ∈ w322549 p K T w') : x * y ∈ w322549 p K T (w + w') := by
  refine w769929.w438820 ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := w769929.w198682 (p := p) I J T (Finset.Subset.refl _)
  rw [h.w445809, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact w769929.w406220 I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem w190906.v692861 (hp : (p : A) = 0) (h : w190906 p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := w769929.w420453 h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (w769929.w045327 (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (w769929.w519672 ⟨(l, i + 1), hi⟩ T s))

theorem w190906.w802741 (hp : (p : A) = 0) (h : w190906 p T) (v : v973332 dep) (w573381 : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← w769929.w420453 h.zero (h.add _), w573381, w769929.w563703, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : v174850 dep →₀ E}

theorem w710721.v796371 (h : w710721 p K t) (I J : v174850 dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, w769929.w026292 h, w769929.w026292 h]
  exact Finset.sum_congr rfl fun L _ => by rw [w769929.w737641]

theorem w710721.v681293 (h : w710721 p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ w189907 p K t S) (hy : y ∈ w189907 p K t S') : x * y ∈ w189907 p K t S'' := by
  refine w769929.w438820 ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, w513829, rfl⟩
  rw [w769929.w026292 h]
  exact w769929.w406220 I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI w513829, rfl⟩

theorem w710721.v343950 (h : w710721 p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : v129527 A dep), Function.Injective f ∧ w190906 p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : w300491 p ι K, f (ev A dep (w300491.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.v796371 I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := w769929.v768555 t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => w769929.w877429 fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [w769929.w198682 I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, w769929.w026292 h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [w769929.w181771 _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [w769929.w855245, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem w160280 (N : ℝ) : ∃ t : v174850 dep →₀ Module.End K (w722469 p dep K N), w710721 p K t ∧
    (∀ I Q, (t I Q : v129527 K dep) = D p K I Q) ∧ ∀ (y : w300491 p ι K) Q, (val t y Q : v129527 K dep) = v159054 dep K y Q := by
  exact ⟨w769929.v675756 p dep K N, w769929.w196016 N, w769929.w473058, w769929.w979039⟩

theorem w482457 [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : v973332 dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : v973332 dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := w769929.w198828 (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (w769929.w196016 (p := p) (dep := dep) (K := K) N).v343950
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have w462571 := congrArg f (hT.v692861 hp l i s hi)
  rw [map_pow, hf, hf] at w462571
  exact (w769929.w625121 _ p ⟨Q, hN⟩).symm.trans (by rw [w462571, w769929.w473058])

theorem w402816 (I : v174850 dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : v174850 dep, w731930 p J = k • w731930 p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [w731930], by rw [pow_zero, w379477]⟩
  | succ k ih =>
    rw [pow_succ]
    refine w769929.w438820 (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, w513829, rfl⟩ _ rfl
    rw [w934202]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← w513829]
    simpa using hL

end w357961.w560388.w846893
