module
public import P.M12791
public import P.M76217
public import P.M11021
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module Matrix w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994
open w439130.V.w564828.v131027.v155653 (w146596 w063276 w369093 w549300
  w934035)
open Fintype (card)

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem w666759 {X : w289150} {g g' : ℕ} (h : g ≤ g') (hX : X.v074912 g) : X.v074912 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => w968506 h (hX.size.1 j),
    fun l => w968506 h (hX.size.2.1 l), fun i => w968506 h (hX.size.2.2 i)⟩

private theorem w582527 {X : w289150} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (w513829 : 0 ≤ J) (hX : X.w639170 g J) :
    X.w639170 g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) w513829
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem w129896 {X : w289150} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.w302273 g Φ) :
    X.w302273 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => w968506 h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem w522612 {X : w289150} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (w573381 : X.w026923 g v) : X.w026923 g' v :=
  ⟨w573381.1, w573381.2.1, fun a i => w968506 h (w573381.2.2 a i)⟩

private def w328027 (X : w289150) (h : AlgebraicIndependent ℚ X.y) : w198150 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem w496484 {G : ℕ → ℕ} (hL : v074912.v602443 G) {X : w289150} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : w854558 g X.y a) (hb : w854558 g X.y b) :
    w854558 (G g) X.y (a + b) ∧ w854558 (G g) X.y (a * b) ∧ w854558 (G g) X.y (-a) ∧
      w854558 (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, w911673⟩ := hL.1 (w328027 X hi) g a b ha hb; ⟨h1, h2, h3, h4, w911673⟩

private theorem w518270 {G : ℕ → ℕ} (hL : v074912.v602443 G) {X : w289150} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : w854558 (G g) X.y (0 : X.K) ∧ w854558 (G g) X.y (1 : X.K) := by
  have hm := (w496484 hL hi (w568469 hg) (w568469 hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem w643710 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) (hD : w857359 G) {X : w289150}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.v074912 g) (w573381 : X.w026923 g v) {f : X.K}
    (hf : w854558 g X.y f) (a : Fin r) : w854558 (G^[3] g) X.y (v a f / f) := by
  have hf₁ : w854558 (G g) X.y f := w968506 (hG.v269580 g).le hf
  have hvf : w854558 (G (G g)) X.y (v a f) :=
    w968506 (hG.v269580 _).le ((hD X g (Fin r) v hX w573381).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (w496484 hL hX.indep hvf (w496484 hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem w571754 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {X : w289150}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, w854558 g X.y (M a k)) (w679712 : ∀ a k, w854558 g X.y (N a k))
    (hγ : ∀ k, w854558 g X.y (γ k)) (k : Fin r) : w854558 (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with w948971
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with w860044
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with w099048
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [w948971, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have w771466 : A *ᵥ Sum.elim x γ = b := by
    rw [w948971, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [w099048, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, w860044, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, w860044]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← w771466, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := w518270 hL hi hg
  have up : ∀ {z : X.K}, w854558 g X.y z → w854558 (G g) X.y z := fun hz => w968506 (w767388.v269580 hG g).le hz
  have hAs : ∀ p q, w854558 (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (w496484 hL hi (w679712 a c) (w679712 a c)).2.2.1
    · exact h0
    · simp only [w948971, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, w854558 (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have w557112 : w854558 (G (G g)) X.y A.det := (hL.2.1 (w328027 X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have w762987 : w854558 (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (w328027 X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : w854558 (G (G (G g))) X.y A.det⁻¹ := (w496484 hL hi w557112 w557112).2.2.2.1
  have w843479 : w854558 (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := w968506 (w767388.v269580 hG _).le w762987
  show w854558 (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (w496484 hL hi hinv w843479).2.1

private theorem w879351 (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem w274824 {K : Type} [Field K] (z : w439130.V.v294081 K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [w439130.v262029.w374723.w374404.v082918 z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => w439130.v262029.w374723.w374404.v939105 z (hM a k) (hx k)

private theorem w140546 {G G₁ H G' : ℕ → ℕ} (hA : w199544 G G₁ H G') :
    w767388 G ∧ w767388 H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, w301506⟩, w197679, hH, w121703⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.w324033 (i := 1) (j := 99) (by norm_num) le_rfl).trans ((w301506 b).trans (w197679 b))
  refine ⟨hG, hH, w301506, fun n => ?_, w121703⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem w894163 {H G' : ℕ → ℕ} (hH : w767388 H) (w121703 : ∀ b, H^[99] b ≤ G' b) {X : w289150} {g : ℕ} {J : ℝ}
    (hX : X.w262278 G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.w324033 le_rfl hg').trans (w121703 g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.w877084 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem w477772 (w290037 : w625587) {G G' : ℕ → ℕ} (values : w189488 G) (hG : w767388 G) {X : w289150}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.w262278 G' g J) :
    X.w131981 (G^[k] g) (G (G^[k] g)) J ∧ X.w262278 G (G^[k + 1] g) J := by
  have hD : X.w262278 G (G^[k + 1] g) J :=
    w290037 G G' X g (G^[k + 1] g) (k + 1) J hG (hG.w016201 _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, w721173, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have w513829 : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨w666759 (hG.w016201 k g) hX.1, w582527 (hG.w016201 k g) w513829 hX.2.1, he ▸ w721173,
    he ▸ hgen⟩, hD⟩

private theorem w014409 {G : ℕ → ℕ} (hG : w767388 G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem w745206 {G : ℕ → ℕ} (hG : w767388 G) {g r n : ℕ} {J : ℝ} (w513829 : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.v904578 (w014409 hG hr hn) (hr.trans (hG.w016201 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.v904578 hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.w188650 g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.v904578 h2 (hG.w016201 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.v707039 h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.v904578 (hG.up h2 (by norm_num)) hs
  have w271105 : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have w422802 : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right w271105 w632629

private theorem w429288 {G H : ℕ → ℕ} (hH : w767388 H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (w513829 : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.w877084 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.w877084 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.v904578 hg le_rfl
  have w304552 : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.v904578 h2 hm) (by norm_num)
  have w688553 : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans w304552
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem w136369 {G : ℕ → ℕ} (hG : w767388 G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have w462571 := w014409 hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.w188650 g
    simp only [Function.iterate_one]; omega
  have w227885 : r * r ≤ G^[1] g := hG.v904578 (i := 0) (by simpa using hr) (by simpa using hr)
  have w483041 : r * r * 2 ≤ G^[2] g := hG.v904578 w227885 h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.v904578 (hG.up w462571 (by norm_num)) w483041
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.v707039 (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.w016201 8 g₁))

private theorem w427386 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem w214810 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem w856994 {K : Type} [Field K] (z : w439130.V.v294081 K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [w439130.v262029.w374723.w374404.v082918 z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => w439130.v262029.w374723.w374404.v939105 z (hM a l) (hN l k)

private theorem w303392 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {X : w289150}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : w854558 n X.y a)
    (hb : w854558 n X.y b) : w854558 (G^[2] n) X.y (a / b) ∧ w854558 (G^[3] n) X.y (1 + a / b) := by
  have hinv : w854558 (G n) X.y b⁻¹ := (w496484 hL hi hb hb).2.2.2.1
  have ha' : w854558 (G n) X.y a := w968506 (hG.v269580 n).le ha
  have w157548 : w854558 (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (w496484 hL hi ha' hinv).2.1
  exact ⟨w157548, (w496484 hL hi (w968506 (hG.v269580 _).le (w518270 hL hi hn).2) w157548).1⟩

theorem w590162 : w859125 := by
  intro w290037 w799321 w406007 w573016 G G₁ H G' hA w949426 w500606 values w406510 w039970 w215121 w609506 w464261 adjoin
    X E Φ r g v Λ J w845670 hΦ w573381 hΛ w365541
  obtain ⟨hG, hH, w301506, hGH, w121703⟩ := w140546 hA
  obtain ⟨w697420, w632629, hJ1⟩ := w894163 hH w121703 w845670
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.w324033 hk le_rfl).trans (w121703 b))
  obtain ⟨w262821, -⟩ := w477772 (k := 8) w290037 values hG (fun b _ => hGG' 12 (by norm_num) b) w845670
  have hsize : X.v074912 g := w845670.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (w406510 X g (Fin r) v hsize w573381.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, w854558 (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    w262821.2.2.2 x (w968506 (hG.v269580 _).le hx)
  have w483853 := (values X (G^[8] g) J).2 w262821
  have w023342 : ∀ f : X.K, f ∈ Φ → ∀ a, w854558 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    w643710 hG w949426 w406510 hsize w573381.1 (hΦ.1.2 f hf) a
  have w411068 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, w146596 v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (w968506 (hG.w324033 (by norm_num) le_rfl) (w023342 _ (hf k) a))
  have w251433 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → w693344 v f ≠ 0 →
      ((w146596 v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← w439130.v262029.w374723.w374404.w722807 X.z _ (w411068 f hf)]
    have hs : w854558 (G (G^[3] g)) X.y (w146596 v f).det :=
      (w949426.2.1 (w328027 X hi) (G^[3] g) (Fin r)).2 (M := (w146596 v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.w016201 3 g)) fun a k => w023342 _ (hf k) a
    exact (w483853 _ (w968506 (hG.w324033 (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, w968821⟩ := w365541
  obtain ⟨f₀, w249376, w239119, hf₀, -⟩ := w968821 none
  have w037852 : ∀ k, f₀ k ∈ Φ := fun k => (w239119 k).1
  have w249979 : ((w146596 v f₀).map X.z.val).det ≠ 0 := w251433 f₀ w037852 hf₀
  have w120545 : (w146596 v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, w848182⟩ : ∃ c₀ : Fin r → ℚ, (w146596 v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((w146596 v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 w249979), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← w848182, show c₀ = 0 from funext h, mulVec_zero])
  have w908846 : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (w146596 v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have w236766 : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have w958389 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        w854558 (G^[8] g) X.y (((w146596 v f₀)⁻¹ * w146596 v f) k l) := by
      intro f hf k l
      have h4 := hG.w016201 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.w877084 3 g)
      have hc := w518270 w949426 hi h1
      have hs := w571754 hG w949426 hi (g := G^[4] g) (le_trans (by omega) (hG.w877084 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (w427386 hG _)) (w146596 v f₀) (w146596 v f)
        (Pi.single l 1) w120545
        (fun a i => w968506 (hG.v269580 _).le (w023342 _ (w037852 i) a))
        (fun a i => w968506 (hG.v269580 _).le (w023342 _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have w597137 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((w146596 v f₀)⁻¹ * w146596 v f).map X.z.val =
          ((w146596 v f₀).map X.z.val)⁻¹ * (w146596 v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((w146596 v f₀)⁻¹ * w146596 v f) a l ∈ X.z.A := fun a l => hgen _ (w958389 f hf a l)
      have hmul : w146596 v f₀ * ((w146596 v f₀)⁻¹ * w146596 v f) = w146596 v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 w120545)
      have w428092 := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [w856994 X.z _ _ (w411068 f₀ w037852) hA] at w428092
      rw [← w428092, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 w249979)]
    intro k
    have w895817 : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, w440787 w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((w146596 v f₀)⁻¹ * w146596 v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, w103763⟩ := w968821 w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (w214810 (by linarith) w), ?_⟩
      have w673175 : c₀ = ((w146596 v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← w848182, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 w249979), one_mulVec]
      have w943817 : c₀ = (((w146596 v f₀)⁻¹ * w146596 v f).map X.z.val) *ᵥ c := by
        rw [w597137 f (fun i => (hfc i).1), ← mulVec_mulVec, w908846 f c w103763, w673175]
      rw [w943817]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := w406007 ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((w146596 v f₀)⁻¹ * w146596 v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) w632629) w895817
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((w146596 v f₀)⁻¹ * w146596 v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (w483853 _ (w958389 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have w073511 : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [w236766 k, w236766 i₀, w745206 hG hJ1 hrs hΦ.1.1 (r := r), w879351 (c₀ k) (c₀ i₀)]
  have w741631 : X.w262278 H (G^[12] g) J :=
    w290037 H G' X g (G^[12] g) 12 J hH (hG.w016201 12 g) (hGH 12 g)
      (fun b _ => (hH.w324033 (by norm_num) le_rfl).trans (w121703 b)) w845670
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.w016201 12 g))
  obtain ⟨X', ε, g₁, ⟨a, w361320, w309871⟩, w866413, w269988, w444377⟩ := adjoin X (G^[12] g) J _ ω hcard w073511 w741631
  obtain ⟨w854199, w892402⟩ := w477772 (k := 10) w290037 values hG
    (fun b _ => (hG.w324033 (by norm_num) le_rfl).trans (w301506 b)) w444377
  have hsize' : X'.v074912 g₁ := w444377.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.w877084 12 g; omega) w866413
  have w618864 : g + 12 ≤ g₁ := (hG.w877084 12 g).trans w866413
  have w728969 : ∀ x, w854558 (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    w854199.2.2.2 x (w968506 (hG.v269580 _).le hx)
  have w851070 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have w260123 : ∀ k, w854558 (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(w518270 w949426 hi' hg₁).2, w968506 (hG.v269580 g₁).le (hsize'.size.2.1 _)]
  have w898550 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [w439130.v262029.w374723.w374404.v511997, one_mul]
    · rw [w361320]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', w352629, w017047, hsurj, hinv⟩ := w799321 X X' ε r g v w573381.1
  have hA₀ := w063276 ε.j v f₀ hf₀
  have w018716 : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, w960908⟩ := hsurj (y ᵥ* ((w146596 v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [w934035 ε.j v u _ w960908, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨w225853, c, hc⟩ := (w017047 u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← w934035 ε.j v u c hc]
      exact (h k).1)
    refine w309871 u w225853 (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have w764960 : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.v269580 g₁).le)
  obtain ⟨w484899, cn, b, w640354, w621878, w803886, w477261, w106091, w441061, w799991, w062432, w557112⟩ :=
    w215121 X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (w666759 (hG.v269580 g₁).le hsize')
      (w522612 (by have := hG.v269580 g₁; omega) w352629) w764960
      (fun i => ⟨w968506 ((by omega : g ≤ g₁).trans (hG.v269580 g₁).le)
        (ε.size g _ (hΦ.1.2 _ (w037852 i))), w260123 i⟩)
      (hinv w573381) ⟨i₀, dite_eq_left rfl⟩ w018716 hsep
  let w572068 : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (w146596 v f).map ε.j
  let w561207 : (Fin r → X.K) → Fin r → X'.K := fun f => (w572068 f)⁻¹ *ᵥ (w572068 f₀ *ᵥ γ)
  have w087268 : ∀ f, w693344 v f ≠ 0 → w572068 f *ᵥ w561207 f = w572068 f₀ *ᵥ γ := fun f hf => by
    simp only [w561207]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (w063276 ε.j v f hf)), one_mulVec]
  have w219636 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, w854558 (G g₁) X'.y (w572068 f a k) :=
    fun f hf a k => w968506 ((hG.w324033 (by norm_num : 3 ≤ 12) le_rfl).trans
      (w866413.trans (hG.v269580 g₁).le)) (ε.size _ _ (w023342 _ (hf k) a))
  have w304845 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → w693344 v f ≠ 0 →
      ∀ k, w854558 (G^[5] g₁) X'.y (w561207 f k) := fun f hf w410702 k =>
    w571754 hG w949426 hi' (g := G g₁) (le_trans hg₁ (hG.v269580 g₁).le)
      (le_trans (by omega) (w427386 hG (G g₁))) (w572068 f) (w572068 f₀) γ (w063276 ε.j v f w410702)
      (w219636 f hf) (w219636 f₀ w037852) w260123 k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => w693344 v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    w561207 (fun k => (F k : X.K)) kl.1 / w561207 (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : w133511 (G^[8] g₁) X'.y S' := by
    classical
    have w359144 : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.w016201 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (w136369 hG hrs hΦ.1.1 w866413)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact w968506 w359144 (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := w304845 (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := w303392 hG w949426 hi' (n := G^[5] g₁) (hg₁.trans (hG.w016201 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact w968506 (hG.w324033 (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', w495162, w720545⟩ := w573016 X' (G^[8] g₁) S' (w666759 (hG.w016201 8 g₁) hsize') hS'
  have w340317 : X'.w302273 (G^[10] g₁) Φ' := w129896 ((w427386 hG _).trans
    (hG.w324033 (i := 9) (j := 10) (by norm_num) le_rfl)) w495162
  have w420520 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => w720545 _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have w817308 : X'.w026923 (G^[10] g₁) b := w522612
    (hG.w324033 (i := 2) (j := 10) (by norm_num) le_rfl) w803886
  have w225198 : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, w563317 f γ' (b x) = w563317 (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.w806907 E w (f k) ∧ w854558 (G^[10] g₁) X'.y (γ' k) ∧
        w440787 w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, w364621, hfc, hf, w103763⟩ := w968821 w
    have w964778 : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, w964778 k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have w598990 : ∀ k, w561207 f k ∈ X'.z.A := fun k =>
      w728969 _ (w968506 (hG.w324033 (i := 5) (j := 10) (by norm_num) le_rfl) (w304845 f w964778 hf k))
    have w380507 : ∀ k, γ k ∈ X'.z.A := fun k =>
      w728969 _ (w968506 (hG.w324033 (i := 1) (j := 10) (by norm_num) le_rfl) (w260123 k))
    have w145537 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, w572068 f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (w411068 f' hf' a k)).1
    have w073022 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (w572068 f').map X'.z.val = (w146596 v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => w851070 _ (w411068 f' hf' a k)
    have hsum : ∀ a, ∑ k, w364621 k * (w146596 v f).map X.z.val a k =
        ∑ k, (w146596 v f).map X.z.val a k * (c₀ i₀ * X'.z.val (w561207 f k)) := by
      intro a
      have h1 : ∑ k, w364621 k * (w146596 v f).map X.z.val a k = θ a := (w103763 a).symm
      have h4 : X'.z.val ((w572068 f *ᵥ w561207 f) a) = X'.z.val ((w572068 f₀ *ᵥ γ) a) := by rw [w087268 f hf]
      rw [w274824 X'.z _ _ (w145537 f w964778) w598990, w274824 X'.z _ _ (w145537 f₀ w037852) w380507,
        w073022 f₀ w037852, w073022 f w964778] at h4
      rw [h1, ← w848182]
      have h5 : ((w146596 v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((w146596 v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← w898550 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have w639332 : ∀ k, c₀ i₀ * X'.z.val (w561207 f k) = w364621 k := fun k =>
      (congrFun (w549300 _ (w251433 f w964778 hf) w364621 _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), w561207 f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (w017047 (b x)).1 (w477261 ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [w369093 ε.j v (b x) c hc f (w561207 f), w369093 ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (w087268 f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (w720545 y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact w420520 _ (w964778 k)
    · intro p hp hE
      rw [w851070 _ (hgen _ (w968506 (hG.w016201 8 g) (hΦ.1.2 _ (w964778 k))))]
      exact (hfc k).2.1 p hp hE
    · exact w968506 (hG.w324033 (i := 5) (j := 10) (by norm_num) le_rfl) (w304845 f w964778 hf k)
    · rw [w639332 k]
      exact (hfc k).2.2
  have w169087 := w464261 X' E Φ' (G^[10] g₁) r w484899 cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J w854199 w340317 w817308
    (w764960.trans (hG.w324033 (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨w968506 ((by omega : g ≤ g₁).trans (hG.w016201 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (w037852 i))),
      w968506 (hG.w324033 (i := 1) (j := 10) (by norm_num) le_rfl) (w260123 i)⟩)
    hi₀ (by rw [w477261]; exact hinv w573381) w441061 w799991 w062432 w557112 w225198
  let e := Fintype.equivFin ((Fin w484899 ⊕ Fin cn) ⊕ Unit)
  have w487726 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have w322230 : X'.w026923 (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => w817308.1 _, w817308.2.1.comp _ e.symm.injective, fun a i => w817308.2.2 _ i⟩
  have w939040 : G^[8] g ≤ G^[10] g₁ :=
    (hG.w324033 (by norm_num : 8 ≤ 12) le_rfl).trans (w866413.trans (hG.w016201 10 g₁))
  have w846333 := w609506 X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J w939040 w262821 w854199
    (w129896 (hG.w016201 8 g) hΦ) w340317 w420520 (w522612 (hG.w016201 8 g) w573381.1) w322230
    (fun u => by rw [w487726, w477261]; exact w017047 u)
  have hvol := (w039970 X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J w854199 w340317 w322230).2.2.2 _ b w817308 w487726.symm
  have hconst := w429288 hH hGH w269988 w697420
  refine ⟨X', Φ', w484899, G^[11] g₁, fun a => b (.inl (.inl a)), w640354,
    (by have := hG.w016201 11 g₁; omega), w892402, w129896 (hG.w324033 (by norm_num) le_rfl) w340317,
    ⟨⟨fun a => w817308.1 _, w817308.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => w968506 (hG.w324033 (by norm_num) le_rfl) (w817308.2.2 _ i)⟩,
      fun a a' => w106091 _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast w621878
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold w289150.w481695 at w846333 ⊢
  rw [hvol] at w169087
  linarith

end w439130.V.w214750.v131027
