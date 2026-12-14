module
public import P.M82260
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w473788

namespace w052364
variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev v175688 (S : w192698) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def w969701 (n : ℤ) (Φ : Set (v175688 S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.v294081 M) (x : Fin (S.r + 1) → M), p.v753664 x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).v753664 fun l => aeval x (φ.1 l)

def w013245 (Φ Ψ : Set (v175688 S)) : Set (v175688 S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem w651024 {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem w849106 {n m : ℤ} {Φ Ψ : Set (v175688 S)} (hΦ : w969701 S n Φ) (hΨ : w969701 S m Ψ) :
    w969701 S (n - m) (w013245 S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, w018247⟩, w533180⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, w774950⟩, w934443⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (w533180 φ hφ w018247) (w934443 ψ hψ w774950)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, w651024]
    exact mul_ne_zero (mul_ne_zero w018247 w774950) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, w651024] at h0
    have h1 := S.G.sound M _ _ _ _ (w533180 φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (w934443 ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, w651024]
    exact h1

theorem w695345 : w969701 S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem w122261 (n : ℤ) : ∃ Φ, w969701 S n Φ := by
  have h1 := w695345 S
  have h0 := w849106 S h1 h1
  rw [sub_self] at h0
  have hm := w849106 S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := w849106 S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, w849106 S hΦ h1⟩

private theorem w184456 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.v294081 M}
    {x y : Fin (S.r + 1) → M} (hx : P.v753664 x) (hy : P.v753664 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.w317189 hy
  rw [w883088.w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem w398732 {A : Set (S.G.v294081 S.E)} {P : S.G.v294081 K} (hA : S.w785189 A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.v753664 ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.v753664 x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, w000881⟩ := w810767 Q b Q.totalDegree le_rfl
  have w984751 := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ w984751 fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (v294081.w627354 p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [w184456 S (v294081.w627354 p) hx w984751, map_mul, w000881 S.E _ hxb, hQ p hp _ hx hxb, mul_zero]
  rw [w184456 S (v294081.w627354 P) hξ w984751, map_mul, w000881 K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem w936015 {A : Set (S.G.v294081 S.E)} {P : S.G.v294081 K} (hA : S.w785189 A P) (n : ℤ) :
    S.w785189 ((n • ·) '' A) (n • P) := by
  intro q e hq w307406
  obtain ⟨Φ, hΦ⟩ := w122261 S n
  obtain ⟨o, ξ, ho, hξ⟩ := v294081.w940428 S.homogeneous P
  obtain ⟨⟨φ, hφ, w018247⟩, w481450⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have w327008 : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := w398732 S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [w327008]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(w184456 S (v294081.w627354 _) hnp hq).1 (w307406 _ ⟨p, hp, rfl⟩), mul_zero]
  rw [w327008, mul_eq_zero, or_iff_right w018247] at h0
  exact (w184456 S (v294081.w627354 _) (w481450 φ hφ w018247) hq).2 h0

private theorem w128534 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 S.E p) :
    ∃ J : AddSubgroup (S.G.v294081 K × S.G.v294081 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.w440010 S.E q := by
  obtain ⟨b, ξ, x, w704338, hpx, -, -, hs⟩ := h.w196662 S.homogeneous
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, w513829, hc⟩ := S.w255103 A.val Subtype.val_injective φ
  refine ⟨J, (w513829 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, w704338, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (w513829 Q q).1 hQ
    exact v294081.w068481 A.val Subtype.val_injective φ z h1 h2

theorem w130611 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 S.E p) (c : S.G.v294081 S.E) :
    (P + S.const K c).w440010 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, w513829⟩ := w128534 S h
  exact w513829 _ _ (J.add_mem hP (hc c))

theorem w543022 (c : S.G.v294081 S.E) : S.const S.E c = c :=
  (S.G.w508735 S.homogeneous _ (v294081.w627354 c)).ext (by simpa using v294081.w627354 c)

theorem w986241 {P : S.G.v294081 K} (hP : S.v129616 P) {S₀ : AddSubgroup (S.G.v294081 S.E)}
    (w209012 : S₀ ≤ S.w885065 P) (w157548 : v140306 S₀) {R : ℕ} (hR : R ≠ 0) : S₀ ≤ S.w885065 (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := w157548 R hR s hs
  obtain ⟨τ, hτ⟩ := w192698.v129616.w428862 S hP
  rw [S.w594019]
  intro p hp
  set b : S.w885065 P := ⟨s', w209012 hs'⟩
  have hb : (b : S.G.v294081 S.E) = s' := rfl
  have w428092 : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.w052213 (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), w428092]
  have h := w130611 S (P := R • P) (p := p) hp (R • s')
  rwa [w543022] at h

theorem w319717 (D : Derivation S.E K K) (P : S.G.v294081 K) (n : ℕ) :
    S.w911943 D (n • P) = n • S.w911943 D P := by
  funext a
  simp only [w192698.w911943, map_nsmul, Pi.smul_apply]

end w052364

open w052364 in
theorem w606039 : w052364 := by
  intro h1 R hR S K _ _ _ _ P hP S₀ w209012 w157548 F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, w428092⟩ := S.w057218 (R • P)
  have hloc : S.w213036 P₀ = S.w213036 (R • P) := by rw [← w428092, S.w052213]
  have hstab : S.w885065 P₀ = S.w885065 (R • P) := by
    unfold w192698.w885065
    rw [hloc]
  have hspec : (R • P).w440010 S.E P₀ := by
    rw [← w428092]
    exact v294081.w068481 K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.w508735 S.homogeneous _ (v294081.w627354 P₀)) (v294081.w627354 P₀)
  have w692779 : S.w486858 P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq w307406 => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.w213036 P₀
      rw [hloc]
      have h := S.w743429 (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).w440010 S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := w936015 S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq w307406
  have w138681 := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact w986241 S hP w209012 w157548 hR) w157548 F hF T _ w692779
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam w605702 D
  have w221876 : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have w646032 : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.w911943 D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v w573381
    obtain ⟨D₁, w731726⟩ := (S.w791428 K₀.val P₀ v).2 w573381
    rw [w428092, w319717] at w731726
    have hv' := w605702 (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun w731726 a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.w911943 D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff w221876, ← h, mul_comm]⟩
    have w887233 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, w887233, or_false] at hv'
    exact hv'
  have hD := w138681 lam w646032
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.w911943 D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v w573381
    induction w573381 using Submodule.span_induction with
    | mem v w573381 =>
      obtain ⟨D₀, rfl⟩ := w573381
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ w573381 hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, w573381, hw, add_zero]
    | smul c v _ w573381 =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, w573381, mul_zero]
  have hmem := (S.w252547 K₀.val (fun _ : Unit => P₀) fun _ => S.w911943 D (R • P)).1
    ⟨D, fun _ => by rw [w428092]⟩
  have h : ∑ a, lam a • S.w911943 D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.w911943 D (R • P) a = (R : K) * ∑ a, lam a • S.w911943 D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.w911943 D (R • P) a = (R : K) * S.w911943 D P a := by
      rw [w319717, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left w221876

end w387988.w430892
