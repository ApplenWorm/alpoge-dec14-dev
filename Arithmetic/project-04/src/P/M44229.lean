module
public import P.M12791
public import P.M85769
public import P.M76217
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750
open w439130.V.w564828.v131027 (v485645 w110534)
open Matrix

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb hg, hz⟩

private theorem w594278 (X : w289150) {g e e' : ℕ} {J : ℝ} (h : X.w131981 g e J) (he : e' ≤ e) :
    X.w131981 g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have w681963 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨w681963.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (w968506 hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right w681963 h0

private theorem w319369 {G G' : ℕ → ℕ} (hGG' : Lift G G') (w727006 : v074912.v602443 G) (X : w289150)
    {g : ℕ} {J : ℝ} (w262821 : X.w131981 g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : w854558 g X.y f) (hd : w854558 (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : w198150 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := w262821.1.indep }
  have hG := hGG'.1
  have hf' : w854558 (G g) X.y f := w968506 hf (hG.w016201 1 g)
  have hinv : w854558 (G (G g)) X.y f⁻¹ := (w727006.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : w854558 (G (G g)) X.y (d f) := w968506 hd (hG.w016201 1 (G g))
  have hq : w854558 (G (G (G g))) X.y (d f * f⁻¹) := (w727006.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact w262821.2.2.2 _ (w968506 hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem w447389 {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have w367731 : r ≤ G^[2] g := hr.trans (hG.w016201 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have hp : 3 ^ r ≤ G^[3] g := hG.v049081 h3 w367731
  have w347094 : r ≤ G^[3] g := hG.up w367731 (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.v904578 w347094 hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem w282898 : w948294 := by
  intro w683356 short G G' hGG' w727006 deriv w039970 X E Φ r g v Λ J w262821 w523915 w559697
  classical
  have w197245 := deriv X g (Fin r) v w262821.1 w559697
  have hr : r ≤ g := by
    have h1 := w197245.1
    have h2 := w262821.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have w854199 : X.w131981 g (G g) J := w594278 X w262821 (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((w039970 X E Φ g (Fin r) v J w854199 w523915 w559697).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.w806907 E w f then X.row v f else 0 with hR
  have w157310 : ∀ w, 0 < v542752 (v485645 w) (R w) := fun w => hvol w
  have w593010 : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.w806907 E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := v131027.w870039.w628774 w683356 short x R w593010 w157310 (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => v131027.w742709.w688834 (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, w965683, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, w965683, fun w => ?_⟩
    obtain ⟨fr, c, w557112, hc, hsum⟩ := hθ w
    have w264725 : ∀ k, X.w806907 E w (fr k) := fun k => by
      by_contra hk
      exact w557112 (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have w908846 : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, w264725 k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, w264725 k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply w557112
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        w319369 hGG' w727006 X w262821 (v a) (w523915.1.2 _ (fr i).2)
          (w197245.2.1 a _ (w523915.1.2 _ (fr i).2))
      have e1 := w439130.v262029.w374723.w374404.w722807 X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, w908846]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have w918091 : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [w918091]
      exact w439130.v262029.w374723.w374404.v767216 X.z
    · rw [hsum a]
      simp only [w908846]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf w789970 a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, w789970, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (w447389 hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end w439130.V.w214750.v131027
