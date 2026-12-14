module
public import P.M28601
public import P.M97410
public import P.M40799
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.w618655.w450958
open w439130.v262029.w988133.v645707.w534390 (w875236 w686845 w055177 w972586 w205133
  w812813 w779593)
open w439130.v262029.w988133.v645707.w764083 (v686540 w587112)
open Fintype (card)
open scoped Matrix

namespace w975720

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem w164211 {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = w930919 q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, w930919]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [w021680]) fun i => ?_
    rcases i with k | j <;> simp [w021680]
  · simp

theorem w470500 (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : v686540 d b f) : v992012 (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := w418337 (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      w586498 (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (w248387 (w903527 (hf.2 k) _) (w266155 (w721313 θ) k))
  rw [Finset.card_range] at this
  exact w586498 (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem w376664 : 𝒮.v703907 c t ϑ ↔ w930919 c t ϑ 𝒮.W = 0 ∧
    w930919 c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (w930919 c t ϑ (𝒮.A l) * w930919 c t ϑ 𝒮.B) ≠ 0 := by
  simp only [w156643.v703907, w156643.v724479, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def w057572 (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.w481404 c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem w059715 (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, w057572 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [w875236, w686845, Fintype.sum_sum_type]
  simp only [w057572, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem w528807 (z : Fin (card σ) → γ → S) : 𝒮.v862333 c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => w057572 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, w059715]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [w059715, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem w776734 {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev w759456 (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev w433429 (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (w620880 γ σ s r n ⊕ w759456 σ s)

def w423018 : Fin s → w433429 γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def w880971 : w433429 γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def w298060 : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (w433429 γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def v493246 [Fintype γ] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (w433429 γ σ s r n) ℤ :=
  subst w423018 w880971 (w055177 𝒮 Sum.inl (w298060 p) (.inl i))

def v198511 (𝒮 : w156643 γ s (σ ⊕ Fin r)) : MvPolynomial (w433429 γ σ s r n) ℤ :=
  subst w423018 w880971 (w534390.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (w534390.lift Sum.inl (𝒮.A l) * w534390.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : w156643 γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (w433429 γ σ s r n) ℤ
  | .inl _ => subst w423018 w880971 (w534390.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * v198511 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, v493246 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (u : w620880 γ σ s r n → S)
  (w : w759456 σ s → S)

omit [Field S] in
theorem w018653 : Sum.elim c (Sum.elim u w) ∘ w423018 = w452128 u := rfl

omit [Field S] in
theorem w180314 : Sum.elim c (Sum.elim u w) w880971 = w406770 u := rfl

theorem w355285 (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst w423018 w880971 (w534390.lift Sum.inl f)) =
      w930919 c (w452128 u) (w406770 u) f := by
  rw [w164211, w812813]
  rfl

theorem w235060 : aeval (Sum.elim c (Sum.elim u w)) (v198511 𝒮) =
    w930919 c (w452128 u) (w406770 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (w930919 c (w452128 u) (w406770 u) (𝒮.A l) * w930919 c (w452128 u) (w406770 u) 𝒮.B) := by
  simp only [v198511, map_mul, map_prod, w355285]

theorem w239261 [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : w930919 c (w452128 u) (w406770 u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : w930919 c (w452128 u) (w406770 u) (𝒮.A (.inl i)) ≠ 0) (hB : w930919 c (w452128 u) (w406770 u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (v493246 𝒮 i p) =
      w930919 c (w452128 u) (w406770 u) (Polynomial.derivative 𝒮.W) *
        w930919 c (w452128 u) (w406770 u) (𝒮.A (.inl i)) * w930919 c (w452128 u) (w406770 u) 𝒮.B *
          w057572 𝒮 c (w452128 u) (w406770 u) (w377315 u) p (.inl i) := by
  have h := w972586 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (w452128 u) (w406770 u) (w298060 p) (.inl i) hW hA hB
  rw [v493246, w164211, w018653, w180314, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [w057572, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [w298060, w021680, w377315]
  · simp only [w057572, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [w298060, w021680, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (u : w620880 γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem w275824 {t : Fin s → S} {ϑ : S} (h : 𝒮.v703907 c t ϑ) :
    w930919 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, w930919 c t ϑ (𝒮.A l) ≠ 0 ∧ w930919 c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem w816148 : (𝒮.v703907 c (w452128 u) (w406770 u) ∧ 𝒮.v862333 c (w452128 u) (w406770 u) (w377315 u)) ↔
    ∃ w : w759456 σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, w477261⟩
    have w537471 := (w376664 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := w275824 𝒮 c hreg
    rw [w528807, w776734 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, w395530.w789469] at w477261
    obtain ⟨R, hR⟩ := w477261
    refine ⟨Sum.elim (fun _ => (w930919 c (w452128 u) (w406770 u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (w930919 c (w452128 u) (w406770 u) (𝒮.A l) * w930919 c (w452128 u) (w406770 u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, w355285]
      exact w537471.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, w235060, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ w537471.2, sub_self]
    · have e := fun p => w239261 𝒮 c u (Sum.elim (fun _ => (w930919 c (w452128 u) (w406770 u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (w930919 c (w452128 u) (w406770 u) (𝒮.A l) *
          w930919 c (w452128 u) (w406770 u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have w384496 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at w384496
      simp only [Matrix.of_apply] at w384496
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, w384496]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, w355285] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, w235060, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (w376664 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := w275824 𝒮 c hreg
    rw [w528807, w776734 _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, w395530.w789469]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => w239261 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section w991617
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem w815197 {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : v992012 b P) (hQ : v992012 b Q) :
    v992012 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact w996726 hP (w480969 hQ)

omit [Fintype γ] [Fintype σ] in
theorem w002415 {τ : Type} (b : ℕ) : v992012 b (1 : MvPolynomial τ ℤ) := by
  simpa using w191211 (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem w908104 (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    v992012 (g + 1) (w298060 (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact w586498 (by omega) (w721313 _)
  · exact w231464 _
  · exact w231464 _
  · simp only [w298060, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact w002415 _
    · exact w231464 _

omit [Fintype γ] in
theorem w758735 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : v686540 g g f) :
    v992012 (4 * g + 1) (subst (w423018 (σ := σ) (r := r) (n := n)) w880971 (w534390.lift Sum.inl f)) :=
  w586498 (by omega) (w470500 _ _ (w779593 Sum.inl_injective hf))

omit [Fintype γ] in
theorem w572470 {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : v686540 g g f) :
    v992012 (4 * g + 1)
      (subst (w423018 (σ := σ) (r := r) (n := n)) w880971 (w534390.lift Sum.inl (Polynomial.derivative f))) :=
  w586498 (by omega) (w470500 _ _ (w779593 Sum.inl_injective (w587112 hf)))

omit [Fintype γ] in
theorem w968226 (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B) (hA : ∀ l, v686540 g g (𝒮.A l)) :
    v992012 ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (v198511 (n := n) 𝒮) := by
  rw [v198511, map_mul, map_prod]
  simp_rw [map_mul]
  have := w524220 Finset.univ _ fun l _ =>
    w248387 (w758735 (σ := σ) (r := r) (n := n) (hA l)) (w758735 hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact w248387 (w572470 hW) this

theorem w135045 (hγ : card γ ≤ g) (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B) (hA : ∀ l, v686540 g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : v992012 (16 * g + s + 21) (v493246 (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, v686540 g g f → v686540 (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => w586498 (by omega) (hf.2 k)⟩
  have h := w470500 (w423018 (σ := σ) (r := r) (n := n)) w880971
    (w205133 𝒮 Sum.inl_injective (w908104 p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact w586498 (by omega) h

variable [DecidableEq σ]

theorem w025031 (hγ : card γ ≤ g) (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B) (hA : ∀ l, v686540 g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : v992012 (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine w586498 ?_ (w758735 (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := w815197
      (w248387 (w721313 (.inr (.inr (.inl ())) : w433429 γ σ s r n)) (w968226 𝒮 hW hB hA))
      (w002415 _)
    refine w586498 ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := w418337 Finset.univ _ fun p _ =>
      w248387 (w135045 𝒮 hγ hW hB hA i p) (w721313 (.inr (.inr (.inr (p, i'))) : w433429 γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : v992012 (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (w433429 γ σ s r n) ℤ) := by
      split_ifs
      · exact w002415 _
      · exact w231464 _
    refine w586498 ?_ (w815197 hs hc)
    nlinarith

end w991617

end w975720

open w975720 in
theorem w672419 : w610049 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨w759456 σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => w586498 (hN.trans hX) (w025031 𝒮 hγ hW hB hA j), fun S _ _ c u => w816148 𝒮 c u⟩
  simp only [w759456, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end w439130.v262029.w988133.v645707.w049159
