module
public import P.M09498
public import P.M90689
public import P.M91775
public import P.M65820
public import P.M72385

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735 IntermediateField
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] [IsAlgClosed k] [w523590 k K]

variable {M : w794575 p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
structure w014759.w009652 (D : w014759 p k) (c c' : w038900 M E) : Prop where
  w528688 : D.G = c.G
  w284285 : w309741 (M.red c.x) (M.red c.y) (w333576 c.G)
  mul_den : c'.x * aevalAeval c.x c.y D.den = aevalAeval c.x c.y D.num
  monic : D.m.Monic
  ne_zero : D.n ≠ 0
  w096180 : D.m ∣ 1 - D.a * D.n
  good : ∀ P : v921748 k K, P.1 (M.red c.x) ≤ 1 → P.1 (aeval (M.red c.x) D.n) = 1 → c.w767388 P
  w603302 : ∀ P : v921748 k K, ¬(P.1 (M.red c.x) ≤ 1 ∧ P.1 (aeval (M.red c.x) D.n) = 1) → c'.w767388 P
  wronskian : aevalAeval (M.red c.x) (M.red c.y)
    (w134753 (w333576 D.G) (w333576 D.den) (w333576 D.num) * D.U) = aeval (M.red c.x) (D.n * D.m)

theorem w901597.w812290 (F : w901597 M E) (hx : w903725 k M.v929462) {D : w014759 p k}
    {c c' : w038900 M E} (hD : D.w009652 c c') {h : K} (hh : h ∈ w943667 k M.v929462 (p + 1)) {B : k[X][Y]} {r : ℕ}
    (hr : r ≤ 2 * p) (hB : h / w093574 k M.v929462 (M.red c.x) ^ (p + 1) * aeval (M.red c.x) D.n ^ r =
      aevalAeval (M.red c.x) (M.red c.y) B) : F.w342140 h = D.v080867 B r := by
  classical
  set x := M.red c.x
  set y := M.red c.y
  have hxt : Transcendental k x := hD.w284285.transcendental
  have w713276 : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h0 => hq (transcendental_iff.mp hxt q h0)
  have hnx : aeval x D.n ≠ 0 := w713276 _ hD.ne_zero
  have w978027 : aeval x D.m ≠ 0 := w713276 _ hD.monic.ne_zero
  have hx0 : x ≠ 0 := fun h0 => hxt (h0 ▸ isAlgebraic_zero)
  obtain ⟨φ, hφ⟩ := c.w089908
  obtain ⟨φ', hφ'⟩ := c'.w089908
  let ψ : v921748 k K → M.Lift := fun P => if P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1 then φ else φ'
  have hψ : ∀ P, M.v024771 E P (ψ P) := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · simp only [ψ, hP, and_self, ite_true]
      exact (hD.good P hP.1 hP.2).v905599 (by rw [hφ, map_zero]; exact zero_le)
    · simp only [ψ, hP, ite_false]
      exact (hD.w603302 P hP).v905599 (by rw [hφ', map_zero]; exact zero_le)
  have hc : ∀ P, M.w636625 E P := fun P => by
    by_cases hP : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact (hD.good P hP.1 hP.2).w705138 hx
    · exact (hD.w603302 P hP).w705138 hx
  have hfin : {P | (ψ P).v645221 c.x ≠ 0}.Finite := by
    refine ((v926655 (k := k) hx0).union (v926655 (k := k) hnx)).subset fun P hP => ?_
    by_cases h1 : P.1 x ≤ 1 ∧ P.1 (aeval x D.n) = 1
    · exact absurd (by simp only [ψ, h1, and_self, ite_true, hφ]) hP
    · by_cases h2 : P.1 x = 1
      · exact Or.inr fun h3 => h1 ⟨h2.le, h3⟩
      · exact Or.inl h2
  rw [F.w712899 hx hc hh c.w346957 hψ hfin]
  set g := h / w093574 k M.v929462 x ^ (p + 1) * φ'.v645221 c.x
  have hoff : ((h / w093574 k M.v929462 x ^ (p + 1)) • fun P => (ψ P).v645221 c.x) = w422662 x (aeval x D.n) g := by
    funext P
    simp only [Pi.smul_apply, smul_eq_mul, w422662, ψ]
    split_ifs <;> first | rfl | simp [hφ]
  rw [hoff]
  obtain ⟨q, hq⟩ := hD.w096180
  have hab : D.a * D.n + q * D.m = 1 := by linear_combination (-1 : k[X]) * hq
  have w974735 := w304832 (M := M) (w853243 hx) ((w646193 hx).1 c.w346957)
    c.aeval_eq_zero hD.mul_den hφ'
  rw [← hD.w528688] at w974735
  have hw := hD.wronskian
  simp only [map_mul] at hw
  have hW : (aevalAeval x y (w134753 (w333576 D.G) (w333576 D.den) (w333576 D.num)) *
      aevalAeval x y D.U) ^ p = (aeval x D.n * aeval x D.m) ^ p := by rw [hw]
  have w036682 : g * aeval x D.n ^ (r + p) * aeval x D.m ^ p =
      -aevalAeval x y (B * w306567 D.G D.num D.den * D.U ^ p) := by
    simp only [map_mul, map_pow]
    linear_combination (φ'.v645221 c.x * (aeval x D.n * aeval x D.m) ^ p) * hB -
      (aevalAeval x y B * φ'.v645221 c.x) * hW + (aevalAeval x y B * aevalAeval x y D.U ^ p) * w974735
  have hg : ∀ P : v921748 k K, P.1 x ≤ 1 → P.1 (g * aeval x D.n ^ (r + p) * aeval x D.m ^ p) ≤ 1 := fun P hP => by
    rw [w036682, Valuation.map_neg]
    exact w090161 P hP (w001267 P (w312797 c.monic) c.w149667 hP) _
  rw [w242976 c.w346957 hab (by omega) hg]
  have w694113 : aeval x D.n ^ (3 * p) = aeval x D.n ^ (2 * p - r) * aeval x D.n ^ (r + p) := by
    rw [← pow_add]; congr 1; omega
  have hfm : aeval x (D.a * D.n) ^ (3 * p) * g * aeval x D.m ^ p = -aevalAeval x y (D.w374670 B r) := by
    simp only [w014759.w374670, map_mul, map_pow, aevalAeval_C] at w036682 ⊢
    linear_combination (aeval x D.a ^ (3 * p) * aeval x D.n ^ (2 * p - r)) * w036682 +
      (aeval x D.a ^ (3 * p) * g * aeval x D.m ^ p) * w694113
  have w829438 : w309741 x y (w333576 D.G) := hD.w528688 ▸ hD.w284285
  set ξ := IntermediateField.AdjoinSimple.gen k x
  have hξ : ∀ q : k[X], algebraMap k⟮x⟯ K (aeval ξ q) = aeval x q := fun q => by
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have w825956 : aeval ξ D.m ≠ 0 := fun h0 => w978027 (by rw [← hξ, h0, map_zero])
  have hf : aeval x (D.a * D.n) ^ (3 * p) * g = algebraMap k⟮x⟯ K ((aeval ξ D.m ^ p)⁻¹) *
      aevalAeval x y (-D.w374670 B r) := by
    rw [map_inv₀, map_pow, hξ, map_neg, ← hfm]
    field_simp
  have w592256 : Algebra.trace k⟮x⟯ K (aeval x (D.a * D.n) ^ (3 * p) * g) =
      aeval ξ (-((D.w374670 B r * derivative (w333576 D.G)) %ₘ w333576 D.G).coeff
        ((w333576 D.G).natDegree - 1)) / aeval ξ (D.m ^ p) := by
    rw [hf, ← Algebra.smul_def, LinearMap.map_smul, w829438.w888190 c.w346957, smul_eq_mul, neg_mul,
      neg_modByMonic, coeff_neg, map_pow, div_eq_inv_mul]
  rw [w800297 c.w346957 (hD.monic.pow p) w592256, neg_modByMonic, coeff_neg, neg_neg]
  rfl

end w439130.w250134
