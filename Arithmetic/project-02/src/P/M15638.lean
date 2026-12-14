module
public import P.M09459
public import P.M16000

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655 Module
open w439130.V.w564828 (w440787)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem w522968 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (w930919 c x Θ W) = w930919 (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [w930919, w930919, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [w021680]
  · cases i <;> simp [w021680]

private theorem w581578 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.v739766 c t ϑ z f = ∑ k, z k * 𝒮.v739766 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [w156643.v739766, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w059715 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ z l = ∑ k, z k * 𝒮.w481404 c t ϑ (Pi.single k 1) l := by
  simp only [w156643.w481404, w581578 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem w467988 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.w481404 c t ϑ z l) = 𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [w156643.w481404, w156643.v739766, map_div₀, map_sub, map_mul, map_sum, w522968]

private theorem w746175 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.v724479 c t ϑ l) = 𝒮.v724479 (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [w156643.v724479, map_div₀, w522968]

private theorem w036655 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.v703907 c t ϑ) : 𝒮.v703907 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← w522968, h1, map_zero]
  · rw [← w522968]; exact (map_ne_zero φ).2 h2
  · rw [← w746175]; exact (map_ne_zero φ).2 (h3 l)


private theorem w208672 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem w875236 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.w481404 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.w481404 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [w059715, Fintype.sum_sum_type]
  rfl

private theorem w414413 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.v015178 c t ϑ I = (Matrix.of fun j i => 𝒮.w481404 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold w156643.v015178
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, w875236]
  simp [Pi.single_apply]

private theorem w860982 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.w481404 c t ϑ (Pi.single k 1) l) := by
  rw [w467988, w208672]

private theorem w104209 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem w718132 [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.w481404 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [w059715, w059715 (z := x)]
  simp_rw [w860982]
  rw [w187995.w604432, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w628294 [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.w679957 ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.w679957 ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.w481404 c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.w481404 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← w718132]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.v724479 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.v724479 c t ϑ :=
    funext fun l => (w746175 _ _ _ _ _ l).symm
  rw [hc, ← w104209, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.v724479 c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.v724479 c t ϑ l) *
      𝒮.w481404 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.v724479 c t ϑ) (pderiv l (ρ i)) * 𝒮.v724479 c t ϑ l) • (ω *
      𝒮.w481404 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem w447835 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.v015178 (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.v015178 c t ϑ I) := by
  rw [w414413, w414413, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, w860982]

private theorem w810139 {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem w615678 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem w509092 : w864192 := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ w741417 hW hd hy hN h1 hyh hz hq
  classical
  have w110546 : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w110546.trans hd
  set R : ℝ := Real.exp (N * h) with w726349
  have w807147 : (N : ℝ) ≤ N * h := by nlinarith
  have w043364 : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have w751008 : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (w187995.w352922 x τ).trans (hmul x hx)
  choose w733626 w978878 w211407 w417135 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, w733626 x with w436225
  have w411812 : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [w436225, ← Finset.mul_prod_erase y w733626 hx, Nat.cast_mul, mul_comm (w733626 x : E), mul_assoc]
    exact (w810139 _).mul (w417135 x)
  have w123570 : (D₀ : ℝ) ≤ R ^ N := by
    rw [w436225, Nat.cast_prod]
    calc ∏ x ∈ y, (w733626 x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (w211407 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, w080892, hj⟩ := w187995.w782496 M (Submodule.subset_span (Set.mem_insert _ _))
  have w525050 : j ≤ N := w080892.trans hd
  set F := M ^ j with w517647
  have w630093 : F * M ≤ F := by rw [w517647, ← pow_succ, hj]
  have w653367 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    w187995.w189020 w630093 j (Submodule.mul_mem_mul ha hb)
  have w716333 : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have w726112 : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using w630093 (Submodule.mul_mem_mul w716333 (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => w653367 _ ha _ hb
        one_mem' := w716333
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a w716333 }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, w034748, hrec⟩ := w187995.w722458 F _ (Submodule.span_pow _ j).symm hinv
  have w453259 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨w860464, h2'⟩ := w187995.w972245 Y D₀ hR1 (fun x hx => ⟨hconj x hx, w411812 x hx⟩) j (ω i) (w034748 i)
    refine ⟨fun τ => (w860464 τ).trans (pow_le_pow_right₀ hR1 w525050), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel w525050]]
    exact ((w810139 D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have w944070 : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (w726112 _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.w481404 (φ ∘ c) t₀ w741417 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.w481404 (φ ∘ c) t₀ w741417 (Pi.single (.inr j) 1) (.inl i)
  have w217862 : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.w481404 (φ ∘ c) t₀ w741417 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [w875236]
    rfl
  obtain ⟨e, he⟩ := w187995.w196189 A T U z w944070 fun v => by
    obtain ⟨w491099, y', w573381⟩ := hW.2.2.1 v
    exact ⟨w491099, y', funext fun i => by rw [w573381 i, w217862, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have w494636 : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have w068572 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using w453259 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have w205450 : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w123570 _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := w187995.w320515 ((w068572 b).2.mul (w411812 _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, w187995.w718361]
  choose z' hz' using hint
  have w457322 : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (w187995.w637302 _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ w354584 : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have w157310 : 0 ≤ R := by linarith
  have w603626 : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have w061437 : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w354342 : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul w603626 (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have w594416 : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, w726349, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have w281423 : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have w843608 : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have w860464 : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, w281423, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast w281423) w843608
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := w594416 _
      _ ≤ _ := w354342
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have w592256 := w457322 (ω' b) (z (b' b) k) (pow_nonneg w157310 N) w157310 (w068572 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul w205450 w592256 (abs_nonneg _) (pow_nonneg w157310 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := w615678 _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := w594416 _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := w354342
  · intro v
    obtain ⟨w491099, y', w573381⟩ := he v
    have w980864 : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (w978878 x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos w980864 _).ne'
    refine ⟨w491099, fun b => y' b / K, fun i => ?_⟩
    rw [w217862, congrFun w573381 i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [w494636]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have w701335 := w036655 φ 𝒮 c t ϑ hreg
    obtain ⟨w674493, w214820⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) w701335 (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact w628294 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) w674493
    intro w I v w159613 hmax w573381 l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.w481404 c t ϑ (Pi.single k 1) l with w468052
    let w919769 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have w223737 : w919769.det ≠ 0 := by rw [← w414413]; exact w159613
    let w243304 : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have w863748 : w243304.det ≠ 0 := by
      have : w243304 = φ.mapMatrix w919769 := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 w223737
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [w875236]
      simp only [w860982, w468052]
    let w277091 : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let w393202 : Fin s → E := Matrix.vecMul (-w277091) w243304⁻¹
    have w716559 : Matrix.vecMul w393202 w243304 = -w277091 := by
      simp only [w393202, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 w863748), Matrix.vecMul_one]
    have w579418 : ∀ i, 𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) w393202) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun w716559 i
      simp only [Matrix.vecMul, dotProduct, w243304, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [w277091]
    have w014073 : ∀ I', 𝒮.v015178 (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.v015178 c t ϑ I') := fun I' =>
      w447835 φ 𝒮 c t ϑ I'
    have w776427 : 𝒮.v015178 (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [w014073]; exact (map_ne_zero φ).2 w159613
    have w010029 := w214820 I w393202 w776427 w579418 l
    set w534939 : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.v015178 c t ϑ I' / 𝒮.v015178 c t ϑ I with w413192
    have w502249 : (fun I' => 𝒮.v015178 (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.v015178 (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (w534939 I') := by
      funext I'
      rw [w413192, map_div₀, w014073, w014073]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at w010029
    simp only [w502249] at w010029
    set w832602 := 𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) w393202) l with w364613
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * w393202 j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) w393202) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have w107972 : ∀ l', 𝒮.w481404 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) w393202) l') := by
      intro l'
      rw [hdir, w718132]
    have hv' : ∀ i, 𝒮.w481404 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [w107972, w579418, mul_zero, map_zero, mul_zero]
    have w920957 : v = v' := by
      have hdiff : Matrix.vecMul (v - v') w919769 = 0 := by
        funext i
        have h1 := w573381 i
        have h2 := hv' i
        rw [w875236] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, w919769,
          Matrix.of_apply, w468052]
        linarith
      have := congrArg (fun x => Matrix.vecMul x w919769⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 w223737), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [w920957, w107972]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [w440787, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(w534939 I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [w440787, Option.elim] at this
        rw [w413192, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast w159613))]
        exact this
      have w601425 : ∀ τ : E →+* ℂ, ‖τ w832602‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ w010029
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := w187995.w107371 (τ w832602) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (w534939 I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (w534939 I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := w187995.w694409 (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ w157310
                  (fun x hx => hconj x hx τ) w534939 hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard w157310
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right w751008 w157310
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * w832602) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * w832602) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul w205450 (w457322 _ _ (pow_nonneg w157310 _) (pow_nonneg w157310 _) (w068572 b).1 w601425) (abs_nonneg _)
              (pow_nonneg w157310 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [w440787, Option.elim, Nat.cast_one, one_mul]
      have w037296 : ∀ I', padicNorm p (w534939 I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [w440787, Option.elim] at h'
        have h'' : padicNorm p (𝒮.v015178 c t ϑ I') ≤ padicNorm p (𝒮.v015178 c t ϑ I) := by exact_mod_cast h'
        rw [w413192, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero w159613).symm)]
        exact h''
      set β : ℕ := ∏ I', (w534939 I').den with w499597
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have w860464 : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have w298629 := (Nat.Prime.prime p.2).dvd_of_dvd_pow w860464
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 w298629
          have h2' := w187995.w477088 (w037296 I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have w613851 : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (w534939 I')) (q (b' b) I l k)) := fun k =>
        w187995.w660523 _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ w411812 w534939
      have w494011 : IsIntegral ℤ μ := ((w810139 _).pow _).mul (w810139 _)
      have w853659 : IsIntegral ℤ (μ * w832602) := by
        refine w187995.w802934 (μ * w832602)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (w534939 I')) (q (b' b) I l k)))
          (fun k => (w494011.pow _).mul (w613851 k)) ?_
        have e : (μ * w832602) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (w534939 I')) (q (b' b) I l k)) *
            (μ * w832602) ^ (k : ℕ) = μ ^ n * (w832602 ^ n + ∑ k : Fin n, aeval (fun I' => φ (w534939 I')) (q (b' b) I l k) *
              w832602 ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, w010029, mul_zero]
      obtain ⟨m, hm⟩ := w187995.w320515 ((w068572 b).2.mul w853659)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * w832602)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * w832602) = ((β ^ n * K : ℕ) : E) * (ω' b * w832602) by
          rw [hμ, hK]; push_cast; ring, w187995.w718361]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * w832602)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end w439130.V.v817492
