import P.M27053

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def v231836 (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem w389470 (A : Matrix ι ι R) : v231836 e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem w578973 (A : Matrix ι ι R) (i j : μ) : v231836 e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [w389470, one_apply]
theorem w148581 (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (v231836 e R A).map f = v231836 e R' (A.map f) := by
  ext i j; simp only [map_apply, w578973]; split_ifs <;> simp [h]
theorem w731821 (A : Matrix ι ι R) : (v231836 e R A)ᵀ = v231836 e R Aᵀ := by
  ext i j; simp only [transpose_apply, w578973, eq_comm]
theorem w662057 (A : Matrix ι ι R) : (v231836 e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem w560171 (k : ι → κ) : Function.Injective (v231836 e R) := fun A B h => by
  ext i j
  simpa [w578973] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem w111236 {A : Matrix ι ι R} (h : IsUnit A.det) : (v231836 e R A)⁻¹ = v231836 e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def v510590 {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem w959096 (A : Matrix ι ι R) (y : μ → R) (k : κ) : v510590 e (v231836 e R A *ᵥ y) k = A *ᵥ v510590 e y k := by
  ext i
  simp only [v510590, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [w578973]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem w550212 (x y : μ → R) : x ⬝ᵥ y = ∑ k, v510590 e x k ⬝ᵥ v510590 e y k := by
  simp only [v510590, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem w004121 {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (v231836 e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem w427634 (A : Matrix ι ι ℤ) : w871141 (v231836 e ℤ A) = v231836 e ℂ (w871141 A) := w148581 e _ (map_zero _) A
theorem w707252 (A : Matrix ι ι ℝ) : v708981 (v231836 e ℝ A) = v231836 e ℂ (v708981 A) := w148581 e _ (map_zero _) A
theorem w658233 (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : v407895 (v231836 e ℤ Ω) x y = ∑ k, v407895 Ω (v510590 e x k) (v510590 e y k) := by
  simp only [v407895, w427634, w550212 e, w959096]
omit [DecidableEq κ] in
theorem w375358 (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem w502848 {N : ℕ} {A B : Matrix ι ι ℤ} (h : w217210 N A B) : w217210 N (v231836 e ℤ A) (v231836 e ℤ B) := fun i j => by
  rw [← map_sub, w578973]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ w938284 : (ι → ℂ) → ℂ}
  {w223361 w059693 : (μ → ℂ) → ℂ}
theorem w768869 (D : w194980 Ω χ J Θ) (D' : w194980 (v231836 e ℤ Ω) χ' (v231836 e ℝ J) w223361) (h : ∀ m, χ' m = ∏ k, χ (v510590 e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (v510590 e y k) = c * w223361 y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (v510590 e y k)) = c • w223361 by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [v510590]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v w573381 y => ?_⟩ fun m => w621164.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.w499379.1.1.comp (by unfold v510590; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.w499379.1.2 (v510590 e p k) (v510590 e q k)
  · rw [w658233, ← Finset.sum_neg_distrib, Finset.sum_div, w375358, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.w499379.2 (v510590 e v k) ?_ (v510590 e y k)
    rw [← w959096, ← w707252, w573381]; rfl
  · rw [w658233, Finset.sum_div, w375358, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.w640621 (v510590 e m k) (v510590 e y k)
theorem w136132 {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : w568688 Ω σ Θ w938284 u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (v510590 e y k) = c * w223361 y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, w938284 (v510590 e y k) = c * w059693 y) :
    w568688 (v231836 e ℤ Ω) σ w223361 w059693 fun N => v231836 e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, w573381⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => w502848 e (h.w555095 N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [w731821, ← map_mul, ← map_mul, ← map_smul]; exact w502848 e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [w427634, w959096]
    exact w573381 N N' x y _ ⟨v510590 e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def w221971 : w613553 G ≃ w613553 g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem w980003 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    v231836 (w221971 ε) R (fromBlocks a b c d) = fromBlocks (v231836 ε R a) (v231836 ε R b) (v231836 ε R c) (v231836 ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem w589499 (R : Type) [CommRing R] : v231836 (w221971 ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, w980003, map_zero, map_neg, map_one, J]
theorem w739274 {τ : w300491 g} (h : τ ∈ w499241 g) : v231836 ε ℂ τ ∈ w499241 G ∧ w040329 (v231836 ε ℂ τ) = v231836 (w221971 ε) ℝ (w040329 τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, w731821, h.1.eq], by rw [w148581 ε _ zero_im]; exact w004121 ε h.2⟩, ?_⟩
  rw [w040329, w040329, w980003, w148581 ε _ zero_im, w148581 ε _ zero_re, w111236 ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem w752345 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, w864701 τ (v510590 (w221971 ε) y k) = c * w864701 (v231836 ε ℂ τ) y := by
  refine w768869 (w221971 ε) (χ' := w344779) (w335355 l1 h) ?_ fun m => ?_
  · rw [w589499, ← (w739274 ε h).2]; exact w335355 l1 (w739274 ε h).1
  · rw [w344779, w550212 ε, Finset.sum_div, w375358]; rfl
theorem w368214 (l1 : v804937) {σ : ℂ ≃+* ℂ} {τ τ' : w300491 g} {u : ℕ → v460876 g ℤ} (h : w180751 σ τ τ' u) :
    w180751 σ (v231836 ε ℂ τ) (v231836 ε ℂ τ') fun N => v231836 (w221971 ε) ℤ (u N) := by
  refine w353593.2 ⟨(w739274 ε h.src).1, (w739274 ε h.tgt).1, ?_⟩
  rw [← w589499 ε]
  exact w136132 (w221971 ε) (w353593.1 h).2.2 (w752345 ε l1 h.src) (w752345 ε l1 h.tgt)

theorem w494766 (A : v460876 g ℚ) : toR (v231836 (w221971 ε) ℚ A) = v231836 (w221971 ε) ℝ (toR A) := w148581 _ _ Rat.cast_zero A
theorem w224466 (A : v460876 g ℤ) : v886128 (v231836 (w221971 ε) ℤ A) = v231836 (w221971 ε) ℚ (v886128 A) := w148581 _ _ Int.cast_zero A
abbrev w444354 : v460876 g ℚ →ₗ⁅ℚ⁆ v460876 G ℚ := (v231836 (w221971 ε) ℚ).toLieHom
theorem w211200 (𝔩 : Lie g) : w398963 (𝔩.map (w444354 ε)) = (w398963 𝔩).map (v231836 (w221971 ε) ℝ).toLinearMap := by
  rw [w398963, w398963, w600514, w600514, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (w494766 ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (w494766 ε A).trans b⟩⟩
theorem w637945 (w285968 : w129794) (k : w613553 g → κ) (𝔥 : Lie G) {Y : v460876 g ℝ} (h : v231836 (w221971 ε) ℝ Y ∈ w398963 𝔥) :
    Y ∈ w398963 (𝔥.comap (w444354 ε)) := by
  have t : w398963 (⊤ : Lie g) = ⊤ := by simpa using (w285968 g).1 ∅
  have i := (w285968 G).1 {𝔥, (⊤ : Lie g).map (w444354 ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (w444354 ε) = (𝔥.comap (w444354 ε)).map (w444354 ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, w211200, w211200, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← w560171 (w221971 ε) k b]
theorem w032704 (w285968 : w129794) (k : w613553 g → κ) {τ : w300491 g} {𝔩 : Lie g} (h : v970510 𝔩 τ) :
    v970510 (𝔩.map (w444354 ε)) (v231836 ε ℂ τ) ∧ (𝔩 ≤ v804134 τ → 𝔩.map (w444354 ε) ≤ v804134 (v231836 ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := w739274 ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun w431854 b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => w637945 ε w285968 k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((w285968 g).2.2.2.2 τ h.1.1).2 _ (w637945 ε w285968 k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (v231836 (w221971 ε) ℚ A)ᵀ * _ + _ * v231836 (w221971 ε) ℚ A = 0
    rw [w731821, ← w589499 ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (v231836 (w221971 ε) ℚ A) - toR (v231836 (w221971 ε) ℚ A) * _ ∈ _
    rw [w211200, w494766, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [w211200]; exact ⟨Y, y.1, rfl⟩
  · change w040329 _ * v231836 (w221971 ε) ℝ Y + v231836 (w221971 ε) ℝ Y * w040329 _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show w040329 τ * Y + Y * w040329 τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((w285968 G).2.2.2.2 _ p1).1.2.2

end w581521.w418758
