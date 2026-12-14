import P.M16746
import P.M69354
import P.M66159
import P.M86320
import P.M55658

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w258468.w795754.Y
open MvPolynomial Set IntermediateField
open w756626 (v071449 w943200 U w187501 w018871)
open w955610 (w001567)
open w848704 (w687479)
open w258468.S (w390524)
open w258468.W (w488775)
open Fintype (card)
open scoped Classical

theorem w745322 (w352298 : w258468.Y.w642896) (down : w803620.w825979) (sub : w803620.w456900) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra w687479 K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : w001567 w687479 r' ≤ w001567 w687479 r) (z : aeval w (v132842 r) = 0) (z' : aeval w' (v132842 r') = 0)
    (n : v132842 r ≠ 0) (d : ∀ m ∈ M, m none ≤ w390524 K w) (gt : GT.w909576 K W) : GT.w909576 K W' := by
  obtain ⟨F, _, _, j, p, w504903, rfl⟩ := gen (k := w687479) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := w687479) r'
  rw [w879837, w879837] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap w687479 F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap w687479 F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, w514042, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', w073415, rfl⟩ := gen (k := F') w'
  let _ : Algebra w687479 E' := ((algebraMap F' E').comp (algebraMap w687479 F')).toAlgebra
  have : IsScalarTower w687479 F' E' := .of_algebraMap_eq fun _ => rfl
  have e : v132842 (j ∘ p) = MvPolynomial.map (algebraMap F K) (v132842 p) := (w524719 (algebraMap F K) p).symm
  have e' : v132842 (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (v132842 p') := (w524719 (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := w807418 down w514042 t i z n gt
  refine up sub t' (w352298 w687479 F' E' F E M σ (v132842 X) p' p v' v tp' w504903 le w073415 w514042 (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((w686402 _ d).trans d1) g1)
  · rw [w578193]
    exact (low i' z').2
  · rw [w578193]
    exact (low i z).2
  · rwa [w578193]

def v337716 (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def w128421 (s : ℕ) : ℕ := U 9 s + (s + 1) * (v337716 s + 2) ^ s + v337716 s + s
def w382937 (s : ℕ) : ℕ := (w128421 s + 1) ^ (s + 1)
def w153357 (s : ℕ) : ℕ := (w128421 s + 9) * (w382937 s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (w153357 s + 1)))))) ≤ w258468.W.w199358 7 (100 ^ 3) s := by
  have c : w488775 7 4 s (v337716 s) := .pow (.v639272 .v570375) (.pow .v952775 (.add .v570375 .v952775))
  have u : w488775 7 203 s (U 9 s) := w488775.mono (w258468.w838288.W.w847157 9 s)
  have c1 : w488775 7 200 s (v337716 s) := c.mono
  have c2 : w488775 7 204 s (v337716 s) := c.mono
  have b : w488775 7 206 s (w128421 s) := .add (.add (.add u (.mul (.v639272 .v570375) (.pow (.v639272 c1) .v570375))) c2) .v570375
  have m : w488775 7 208 s (w382937 s) := .pow (.v639272 b) (.v639272 .v570375)
  have w747348 : w488775 7 208 s (w128421 s) := b.mono
  have p : w488775 7 210 s (w153357 s) := .mul (.add w747348 .v952775) (.add m .v570375)
  have g : w488775 7 212 s (99 * (w153357 s + 1)) := .mul .v952775 (.v639272 p)
  generalize 99 * (w153357 s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    w018871 (b := 41) (w018871 (b := 21) (w018871 (b := 12) (w018871 (b := 3) le_rfl)))
  exact w488775.mono (w488775.v987712 (h.trans (w258468.w838288.W.w847157 76 x)) g)

theorem w992543 (s : ℕ) : s ≤ v337716 s ∧ w128421 s < w382937 s ∧ (U 9 s + 1) ^ s ≤ w382937 s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ w153357 s ∧ w382937 s + s ≤ w153357 s ∧
    (s + 2) * w382937 s ≤ w153357 s ∧ U 9 s + (s + 1) * (v337716 s + 2) ^ s + v337716 s + s = w128421 s := by
  have e : U 9 s + (s + 1) * (v337716 s + 2) ^ s + v337716 s + s = w128421 s := rfl
  have a : (U 9 s + 1) ^ s ≤ w382937 s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (w471864 : w258468.S.w803537) (w613083 : w258468.S.w665212) (va : w258468.w872511.w380666) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : w803620.v893965.v468098 s X) (h : w803620.v893965.w685947 e X) (w685942 : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (w570428 : c ≤ B) (w074350 : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (v132842 (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (v132842 (co (some (some o)))) / aeval ξ (v132842 (co none))) ∧
      aeval (fun o => aeval ξ (v132842 (co (some o))) / aeval ξ (v132842 (co none))) (v132842 r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (v132842 r) = 0 ∧ v132842 r ≠ 0 ∧ (∀ m ∈ M', m none ≤ w390524 K w) ∧ GT.w909576 K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, w665027, -, -, hW, w492572, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, w170434, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (w879837 j₀ ξ) P).symm.trans (w665027 P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, w731930, w784294, hw⟩ := w471864 va K L₀ N s _ ξ cut hξ w170434 W gt ⟨j⟩
  obtain ⟨a, b, w015032, w271599, w277002, hab⟩ := hw j
  have w626790 : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := w731930.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => v616128 w731930 (.of_comp j i)
  obtain ⟨R, hR, w214359, w678029⟩ : ∃ R, w001567 K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = w390524 K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [w626790] at ind dp ⊢
    exact w613083 K L₀ N s _ ξ cut hξ w170434 c n1 (Fin d) a b (fun o => (w015032 o).trans w685942) (w271599.trans w685942) ind dp
  have w669257 : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have w588463 : R ∈ w001567 K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, w069117, w717726⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (w271599.trans w685942).trans w570428
    | some o => exact ((w015032 o).trans w685942).trans w570428
  obtain ⟨M', w803227, w443761, w283564⟩ := box (B := B) (fun _ : Unit => R) fun _ => w678029.trans w074350
  have w371869 : ∀ m ∈ M', m none ≤ w390524 K w := fun m hm =>
    ((w443761 m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (w214359.trans_le (w064551 j w731930))
  have w678882 : aeval w R = 0 := (w879837 j w).le w588463
  rw [w626790] at ind w588463
  have e1 : v132842 (co none) = b := w717726 none
  have e2 : ∀ o, v132842 (co (some o)) = a o := fun o => w717726 (some o)
  have w694113 : v132842 (w803227 ()) = R := w283564 ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, w803227 (), hd, o097893 w492572 w731930, hξ,
    fun m hm => (w069117 m hm).1, fun m hm => (w443761 m hm).1, ?_⟩
  simp only [e1, e2, w694113]
  exact ⟨w277002, ind, w588463, w784294, w731930.1, w678882, w669257, w371869, gt⟩

theorem v761359 {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.w909576 K W) : ∃ e, w803620.v893965.w685947 e X := by
  obtain ⟨f, hf⟩ := v758983 d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have w545244 : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, w514042, w573381⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext w573381
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v w514042 (.of_comp (adjoin K (range u)).val ?_) ((w879837 (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact w545244.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact w545244
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (w471864 : w258468.S.w803537) (w613083 : w258468.S.w665212) (w352298 : w258468.Y.w642896) (down : w803620.w825979) (sub : w803620.w456900) (w455305 : w756626.w316072) (w296653 : w756626.w126738)
    (w271994 : w756626.w955294) (cmp : w756626.w720146) (w712678 : w756626.w314714) (va : w258468.w872511.w380666) {K ι : Type} [Field K] [Algebra w687479 K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) w687479)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, v071449 s A) (hη : w756626.w179820 s η) (hκ : w756626.w997872 (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (w001567 w687479 η) κ)
    (h : w803620.v893965.w685947 e (w258468.Y.v795964 T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (w809400 : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, w803620.v893965.w685947 e (w258468.Y.v795964 T η) := by
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  have : Countable w687479 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  have cut : w803620.v893965.v468098 s (w258468.Y.v795964 T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (w083750 κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [w258468.Y.v795964, mem_setOf_eq, forall_mem_image, w687462]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, w069117, w443761, w277002, ind, w588463, w784294, w507647, w678882, w669257, w371869, gt⟩ :=
    first w471864 w613083 va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := w403806 w455305 w296653 w271994 (g := g) (X := w258468.Y.v795964 T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.w942729 (w756626.w997872.self η)).v034485 ((w187501 20 _).trans (w187501 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (w187501 3 g).trans ((w187501 9 _).trans (w187501 9 _))
  have w335936 : card M ≤ m := (v728609 w069117).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (v728609 w443761).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have w283166 : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) w335936) cM'
  generalize (s + 2) * m = q at w809400 w283166
  obtain ⟨c', w942729, le'⟩ := w700363 cmp w712678 (fun k E _ _ _ _ _ _ => w258468.w069090.Y.v602423 k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, w005195, w399667, -⟩ := v424036 (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have w474137 : ∀ P, aeval w005195 P = 0 ↔ ∀ x ∈ w258468.Y.v795964 T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 w399667 P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, w258468.Y.v795964])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨w545244, hR'⟩ := v159054 w455305 w296653 (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := w258468.Y.v795964 T κ) (X' := w258468.Y.v795964 T η) (ξ := ξ) (w005195 := w005195)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (w069117 m hm).trans_lt (by omega))
    (fun m hm => (w443761 m hm).trans_lt (by omega)) (by omega) w942729 (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) w474137 w277002 ind w588463
  refine v761359 w474137 (fun o => v132842 (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o w545244 hR' fun W' _ _ v w514042 w136914 w011396 =>
    w745322 w352298 down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) w784294 w514042 w507647 w136914 (fun P hP => ?_) w678882 w011396 w669257 w371869 gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem w087040 (w471864 : w258468.S.w803537) (w613083 : w258468.S.w665212) (w352298 : w258468.Y.w642896) (down : w803620.w825979) (sub : w803620.w456900) (w455305 : w756626.w316072) (w296653 : w756626.w126738)
    (w271994 : w756626.w955294) (cmp : w756626.w720146) (w712678 : w756626.w314714) : w258468.Y.w232692 := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (w153357 s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, w570428, w074350, w809400, w888237, w539055, w892391⟩ := w992543 s
  have w131407 : N ≤ s := (Nat.le_add_left N _).trans hs
  have w533896 : (N + 1) * (v337716 s + 2) ^ N ≤ (s + 1) * (v337716 s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ w131407) (Nat.pow_le_pow_right (Nat.succ_pos _) w131407)
  have w211120 : (s + 2) ^ 2 ^ (N + 16) ≤ v337716 s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right w131407 16))
  refine mid w471864 w613083 w352298 down sub w455305 w296653 w271994 cmp w712678 va (c := v337716 s) (B := w128421 s) (m := w382937 s) (g := 99 * (w153357 s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨w211120, n1, ?_, w533896.trans ?_, ?_⟩
  all_goals
    clear w533896 w211120 hκ
    omega

end w258468.w795754.Y
