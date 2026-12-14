import P.M41489
import P.M92084
import P.M88187
import P.M73004
set_option autoImplicit false

namespace w438756.w338377
open Matrix NumberField MvPolynomial w955610 E291425 w456828 Height Sum w439130 w439130.V w439130.V.w618655 w439130.w906888 w439130.w906888.w487073 w858682.w114293
export w858682.w114293 (w107538 w181772 w553964 w265827 w221899 w932599 w279451 w925231 w779527)
open Fintype (card)
open Module (finrank)
open w901613 (w168457 w406690 v778051)
noncomputable section
attribute [local irreducible] T
theorem w512876 (F : Type) [Field F] [NumberField F] : 0 ≤ w901613.w360195 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem v207317 {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + w901613.w360195 F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (w512876 F)).trans h
theorem w566004 : w164138 := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* w687479 := algebraMap K.F w687479
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := w351078.w195137 (K := K.F) (j.codRestrict _ m') (top_unique ((v479243 k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .v570375 (w433651 0 g)
  have c : g * g + g ≤ T 2 g := w560616 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (w351078.v957874 a b d l (w512876 K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (v207317 h)))⟩
theorem w873597 {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (w277002 : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, w042049, w182631⟩ := w181772 (z := N * z) r w277002 ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, w042049, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 w182631⟩
theorem w565990 : w301542 := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d w314287 w380270 hm bu H0 hy ne v j w573381 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 w314287
  have w753680 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have w951490 : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, w753680, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 w042049 w182631 using fun l => w873597 (d l) (mul_pos w314287 w314287) (hm l).1 (w951490 l)
  obtain ⟨𝓔, hE, w814766⟩ := w779527 g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .v570375 (w718892 0 h)
  obtain ⟨ρ, w575353, r1, t, r2, w080042⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, v992012 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => w221899 (w925231 (w279451 (w932599 (g := g) (w380270.trans Nat.lt_two_pow_self.le))
      ((w283160 _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (w560616 4 0 ((((G 0 w380270).mul (G 0 w380270)).add ((G 0 le_rfl).add (.v952775 (a := 4)))).mul (.mono ((G 0 le_rfl).add (.v952775 (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ w042049 l), _, fun l => mul_ne_zero (w182631 l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [w107538, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at w573381 hj
  obtain rfl : (fun b => w015344 (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((w814766 (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact w560616 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => w221899 (w575353 i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨w221899 (bu _ _) (w433651 4 g), w932599 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [w080042, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, w080042]⟩
    (fun k => by simp [w573381]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, w087246, w105579⟩ => ne ⟨Q, q0, w221899 w087246 (w161764 hE), by rwa [hx] at w105579⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := v778051 E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := w858682.w114293.v387518 (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos w314287 w314287) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [w753680, w314287, n1]⟩, (), by simpa using w951490 l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using w094009 p N⟩, (), by simpa using w265827 p (hm l).1⟩
    rw [w406690 _ n0, w168457.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (w553964 (Nat.cast_pos.2 (mul_pos w314287 w314287))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .v570375 (w718892 18 h)
    w560616 5 18 (((a 3 w380270).mul (a 3 w380270)).add (((Le.v570375 hE).mul (Le.v570375 hE).v576702).mul .v952775))
  have D1 := v207317 dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((w456828.B.w474055.w668957 _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((w718892 4 cs).trans (Nat.le_succ _)))
end
end w438756.w338377
