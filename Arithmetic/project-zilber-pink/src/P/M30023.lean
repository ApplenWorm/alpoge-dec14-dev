import P.M38515

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w738394
open Matrix Complex w581521 w892357
open w810138 (w613553 v460876 w300491 w238469 w805591 w073643)
open w228282 (v602622 w601501 w772616 w599178 w819929 w867821 w907858 w781981 w694113 v708981)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem w246133 (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem w175724 (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
    (d : LinearMap.det (N ∘ₗ C) ≠ 0) : Nonempty (P ≃ₗ[ℂ] A) ∧ ∀ κ : P ≃ₗ[ℂ] A, ∃ c, ∀ Γ : V →ₗ[ℂ] V,
      LinearMap.det (N ∘ₗ Γ ∘ₗ C) = c * LinearMap.det (hat ∘ₗ Γ ∘ₗ C ∘ₗ κ.toLinearMap) := by
  have b : Function.Bijective (N ∘ₗ C) := (LinearMap.equivOfDetNeZero _ d).bijective
  have s : ∀ x, ∃ y, N (C y) = N x ∧ hat (C y) = hat x := fun x => (b.2 (N x)).imp fun y e =>
    ⟨e, sub_eq_zero.1 (by rw [← map_sub, ← k, map_sub]; exact sub_eq_zero.2 e)⟩
  let θ := LinearEquiv.ofBijective (hat ∘ₗ C) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    (injective_iff_map_eq_zero _).1 b.1 y ((k _).2 e), fun p => by
      obtain ⟨x, rfl⟩ := o p; exact (s x).imp fun _ h => h.2⟩
  refine ⟨⟨θ.symm⟩, fun κ => ⟨LinearMap.det (κ.symm.toLinearMap ∘ₗ N ∘ₗ C ∘ₗ θ.symm.toLinearMap), fun Γ => ?_⟩⟩
  rw [← LinearMap.det_conj _ κ.symm, ← LinearMap.det_comp]
  refine congrArg _ (LinearMap.ext fun p => ?_)
  obtain ⟨y, e1, e2⟩ := s (Γ (C (κ p)))
  change κ.symm (N (Γ (C (κ p)))) = κ.symm (N (C (θ.symm (hat (Γ (C (κ p)))))))
  rw [← e2, show hat (C y) = θ y from rfl, θ.symm_apply_apply, e1]
theorem v236714 (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem w569985 {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def v879687 (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem w112458 (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : v879687 q M x t = M *ᵥ x t := rfl
theorem w472009 (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (v879687 q M) = M.det ^ q := by
  rw [v879687, LinearMap.det_pi]; simp
theorem w942315 [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : v879687 q (M * N) = v879687 q M ∘ₗ v879687 q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def w508730 (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem w508730.w536605 (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : w508730 F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem w508730.w830172 (h : w508730 F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem w508730.k (A : Matrix a b ℂ) : w508730 fun _ : κ → ℂ => A := .w536605 fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem w508730.add (h : w508730 F) (h' : w508730 F') : w508730 fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem w508730.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : w508730 F) (h' : w508730 F') : w508730 fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem w508730.congr (h : w508730 F) (e : ∀ x, F x = F' x) : w508730 F' := funext e ▸ h
theorem w508730.v159054 (h : w508730 F) : w508730 fun x => (F x)ᵀ := .w536605 fun i j => h.w830172 j i
theorem w508730.v957874 [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : w508730 Φ := .w536605 fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem w455305 {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := w508730.v957874 ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : w300491 G} {X Z : v460876 G ℂ}
theorem w219570 (h : T.IsSymm) : w805591 T = (w073643 T)ᵀ * J (Fin G) ℂ := by
  rw [w805591, w073643, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem w353303 (h : T.IsSymm) (s : w238469 X) : w805591 T * X = -((X * w073643 T)ᵀ * J (Fin G) ℂ) := by
  rw [w219570 h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem w812288 (h : X * w073643 T = I • w073643 T) {z : w613553 G → ℂ} (a : X *ᵥ z = -I • z) (b : w805591 T *ᵥ z = 0) : z = 0 := by
  have e : z = w073643 T *ᵥ (z ∘ Sum.inr) := by
    rw [w805591, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [w073643, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem w353350 {γ : v460876 G ℤ} (h : (w810138.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * w073643 T = w073643 (w810138.v089970 γ T) * w810138.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), w073643, fromBlocks_mul_fromRows]
  rw [w073643, fromRows_mul, w810138.v089970, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [w810138.den]
theorem w948822 (γ : w810138.w467740 G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem w603337 (γ : w810138.w467740 G) (h : (w810138.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (w810138.v089970 γ.1 T).IsSymm) :
    (w805591 (w810138.v089970 γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : w300491 G) (0 : w300491 G)).det * (w810138.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (w810138.den _ _), ← det_mul, w219570 s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← w353350 h, transpose_mul, Matrix.mul_assoc (w073643 T)ᵀ, Matrix.mul_assoc (w073643 T)ᵀ,
    SymplecticGroup.mem_iff'.1 (w948822 γ), ← w219570 s, w805591, fromCols_mul_fromRows]
  simp
theorem w666946 {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : v460876 G R} (h : w238469 A) :
    w238469 (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [w238469, ← Matrix.map_J _ f]; exact this
theorem w728920 : w238469 (0 : v460876 G ℂ) := by simp [w238469]
variable (c : ℂ) (a : v460876 g ℂ) (v : w772616 g r ℂ) (S : w599178 r ℂ) (T : w300491 (g + r))
theorem w974510 (i : w613553 g) (j : Fin r) : v602622 c a v S (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j))) = v i j := by simp [v602622, w228282.w683382]
theorem w140001 : v602622 0 0 (0 : w772616 g r ℂ) 0 = 0 := by simp [v602622, w228282.w683382]
theorem w658901 (M : w819929) (t : ℂ) : t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := by
  simpa only [w140001, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem w947368 (M : w819929) (c' : ℂ) (a' : v460876 g ℂ) (v' : w772616 g r ℂ) (S' : w599178 r ℂ) :
    v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem w603843 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem w354410 (i : Fin g) (j : Fin r) :
    (w805591 T * v602622 0 0 v S * w073643 T) (Fin.castAdd r i) (Fin.natAdd g j) = (w805591 (w228282.v918804 T) * v) i j := by
  simp [mul_apply, ← (w694113 g r).sum_comp, v602622, w228282.w683382]
  simp [w694113, w805591, w073643, one_apply, w228282.v918804, w603843]
theorem w064359 (i j : Fin r) : (w805591 T * v602622 0 0 (0 : w772616 g r ℂ) S * w073643 T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (w694113 g r).sum_comp, v602622, w228282.w683382]
  simp [w694113, w805591, w073643, one_apply]
end
end w175273.w738394
