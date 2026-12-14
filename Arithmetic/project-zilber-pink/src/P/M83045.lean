import P.M66288

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix Polynomial IsLocalRing
variable {R B A A' : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing A'] {p r : ℕ} {V : ValuationSubring ℂ}

def v132842 : (Fin r → A) →ₗ[A] A[X] := Fintype.linearCombination A fun l => X ^ l.1
theorem w577540 (a : Fin r → A) : v132842 a = ∑ l, C (a l) * X ^ l.1 := by simp [v132842, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem w640288 (a : Fin r → A) (l : Fin r) : (v132842 a).coeff l = a l := by simp [w577540, coeff_X_pow, Fin.val_inj]
theorem w179338 (f : A →+* A') (a : Fin r → A) : (v132842 a).map f = v132842 (f ∘ a) := by simp [w577540, Polynomial.map_sum]
abbrev w066881 (f : A →+* A') : A[X][X] →+* A'[X][X] := mapRingHom (mapRingHom f)
theorem w201548 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) : (w066881 f D).eval (v132842 (f ∘ a)) = (D.eval (v132842 a)).map f :=
  w179338 f a ▸ (eval_map _ _).trans (eval₂_at_apply (mapRingHom f) _)
theorem w081045 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) :
    (w066881 f D).derivative.eval (v132842 (f ∘ a)) = (D.derivative.eval (v132842 a)).map f := (congrArg _ (derivative_map _ _)).trans (w201548 f _ a)
def w779333 (r : ℕ) (Q : A[X]) (μ : ℕ) : Matrix (Fin r) (Fin r) A := of fun j l => (Q * X ^ l.1).coeff (μ + j)
theorem w793069 (f : A →+* A') (Q : A[X]) (μ : ℕ) : f (w779333 r Q μ).det = (w779333 r (Q.map f) μ).det :=
  (f.map_det _).trans (congrArg det (Matrix.ext fun j l => by simp [w779333, ← coeff_map]))
theorem w924723 [IsDomain A] {Q : A[X]} (q : Q ≠ 0) : (w779333 r Q Q.natDegree).det ≠ 0 := by
  rw [det_of_upperTriangular (M := w779333 r Q Q.natDegree) fun j l (c : l < j) => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ q]; omega)]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by simpa [w779333] using q
theorem w596958 (D : A[X][X]) {I J : Ideal A} (l : J ≤ I) {u₀ u z : Fin r → A} (a : ∀ i, (u - u₀) i ∈ I) (b : ∀ i, z i ∈ J) (μ : ℕ)
    (j : Fin r) : (D.eval (v132842 (u + z))).coeff (μ + j) - (D.eval (v132842 u)).coeff (μ + j) -
      (w779333 r (D.derivative.eval (v132842 u₀)) μ *ᵥ z) j ∈ J * I := by
  have m : ∀ (I : Ideal A) (a : Fin r → A), (∀ i, a i ∈ I) → v132842 a ∈ I.map C := fun I a t =>
    w577540 a ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (t i))
  obtain ⟨k, e⟩ := D.binomExpansion (v132842 u) (v132842 z)
  obtain ⟨k', e'⟩ := D.derivative.evalSubFactor (v132842 u) (v132842 u₀)
  rw [show (w779333 r (D.derivative.eval (v132842 u₀)) μ *ᵥ z) j = (D.derivative.eval (v132842 u₀) * v132842 z).coeff (μ + j) by
    simp [w779333, mulVec, dotProduct, w577540 z, Finset.mul_sum, mul_left_comm _ (C _), mul_comm (z _)], ← coeff_sub, ← coeff_sub,
    map_add v132842, show D.eval (v132842 u + v132842 z) - D.eval (v132842 u) - D.derivative.eval (v132842 u₀) * v132842 z =
      v132842 z * (k' * v132842 (u - u₀) + k * v132842 z) by rw [map_sub]; linear_combination e + v132842 z * e']
  exact Ideal.mem_map_C_iff.1 (Ideal.map_mul C J I ▸ Ideal.mul_mem_mul (m _ _ b) (add_mem (Ideal.mul_mem_left _ _ (m _ _ a))
    (Ideal.mul_mem_left _ _ (m _ _ fun i => l (b i))))) _
variable (i : Fin r)
def w063846 (φ : R →+* A) (u : A[X]) : MvPolynomial (Option (Fin r)) R →+* A[X][X] := MvPolynomial.eval₂Hom (C.comp (C.comp φ))
  fun q => q.elim X fun l => C ((if l = i then u else 0) - X ^ l.1)
theorem w040271 (f : A →+* A') (φ : R →+* A) (u : A[X]) (Δ) : w066881 f (w063846 i φ u Δ) = w063846 i (f.comp φ) (u.map f) Δ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (w066881 f).comp (w063846 i φ u)) (by simp [w063846]) fun q => by
    cases q <;> simp [w063846, apply_ite (Polynomial.map f), -map_sub]) Δ
theorem w176455 {K : Type} [Fintype K] {x : R →+* A} {Δ c} {a : K → Option (Fin r) → A} (u : A[X])
    (h : MvPolynomial.map x Δ = ∏ k, .C c * ∑ q, .C (a k q) * .X q) :
    w063846 i x u Δ = ∏ k, C (C c) * (C (C (a k none)) * X + C (C (a k i) * u - v132842 fun l => a k (some l))) := by
  rw [show w063846 i x u Δ = w063846 i (.id A) u (Δ.map x) from
    (MvPolynomial.eval₂_map x _ (C.comp (C.comp (.id A))) Δ).symm, h]
  simp [w063846, w577540, mul_sub, apply_ite C]
variable (ι : R →+* B) (g : Fin r → B) (F₀ : Fin r → R)
def w309457 (x' : B →+* V) : Prop := x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
variable {i ι g F₀}
theorem v749107 {K : Type} [Fintype K] {z : K → B →+* V} {x : R →+* V} {c : V} (c0 : c ≠ 0) (w617143 : Function.Injective z)
    (w020316 : ∀ x' : B →+* V, x'.comp ι = x ↔ ∃ k, z k = x') {Δ : B → MvPolynomial (Option (Fin r)) R} (w209388 : ∀ β,
      MvPolynomial.map x (Δ β) = ∏ k, .C c * ∑ q : Option (Fin r), .C (z k (q.elim (g i * β) g)) * .X q)
    (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) (u : ∃! x' : B →+* V, x'.comp ι = x ∧ w309457 i ι g F₀ x') :
    ∃ (x' : B →+* V) (F : Fin r → V) (P : V[X][X]) (γ : V), x'.comp ι = x ∧ w309457 i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * F j) ∧
      residue V ∘ F = residue V ∘ x ∘ F₀ ∧ γ ≠ 0 ∧ (P.eval (v132842 F)).map (residue V) ≠ 0 ∧
      w063846 i x 0 (Δ 1) = C (C γ) * ((X - C (v132842 F)) * P) ∧ ∀ β, (w063846 i x (v132842 F) (Δ β)).coeff 1 = C (γ * x' β) * P.eval (v132842 F) := by
  classical
  obtain ⟨x', ⟨a1, a2⟩, a3⟩ := u
  obtain ⟨k₀, rfl⟩ := (w020316 _).1 a1
  choose F f1 f2 using a2.2
  have w207706 : ∀ j, residue V (F j) = residue V (x (F₀ j)) := fun j => a1 ▸ Ideal.Quotient.eq.2 (f2 j)
  have : ∀ k, ∃ (γ : V) (a : Fin r → V), γ ≠ 0 ∧ (∀ l, z k (g l) = γ * a l) ∧
      (k ≠ k₀ → (C (a i) * v132842 F - v132842 a).map (residue V) ≠ 0) := fun k => by
    have : Nonempty (Fin r) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun l => V.valuation (z k (g l))
    choose a ha using fun l => (V.valuation_le_iff _ _).1 (hj l)
    replace ha : ∀ l, z k (g l) = z k (g j) * a l := fun l => Subtype.ext ((ha l).symm.trans (mul_comm _ _))
    have w271445 : z k (g j) ≠ 0 := fun e => (n (z k)).elim fun l t => t (by rw [ha, e, zero_mul])
    refine ⟨_, a, w271445, ha, fun t e => t (w617143 (a3 _ ⟨(w020316 _).2 ⟨k, rfl⟩, ?_⟩))⟩
    replace e : ∀ l, residue V (a i) * residue V (F l) = residue V (a l) := fun l => by
      simpa [w640288, sub_eq_zero] using congrArg (coeff · l) e
    obtain ⟨w, hw⟩ := (residue_ne_zero_iff_isUnit (a i)).1 (left_ne_zero_of_mul_eq_one ((e j).trans (by
      rw [← mul_left_cancel₀ w271445 ((mul_one _).trans (ha j)), map_one])))
    refine ⟨ha i ▸ mul_ne_zero w271445 (hw ▸ w.ne_zero), fun l => ⟨w⁻¹.1 * a l, by
      rw [ha i, ← hw, mul_assoc, w.mul_inv_cancel_left, ← ha], (residue_eq_zero_iff _).1 ?_⟩⟩
    rw [map_sub, map_mul, ← e, ← hw, ← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul, w207706, ← (w020316 _).2 ⟨k, rfl⟩]
    exact sub_self _
  choose γ a w747348 w583709 w462446 using this
  have p1 : ∀ k, (v132842 fun l => z k (g l)) = C (γ k) * v132842 (a k) := fun k => by
    rw [← smul_eq_C_mul, ← map_smul]; exact congrArg v132842 (funext (w583709 k))
  have p2 : (v132842 fun l => z k₀ (g l)) = C (z k₀ (g i)) * v132842 F := by rw [← smul_eq_C_mul, ← map_smul]; exact congrArg v132842 (funext f1)
  refine ⟨_, F, ∏ k ∈ Finset.univ.erase k₀, (C (C (a k i)) * X - C (v132842 (a k))), c * z k₀ (g i) * ∏ k ∈ Finset.univ.erase k₀, c * γ k,
    a1, a2, f1, funext w207706, mul_ne_zero (mul_ne_zero c0 a2.1) (Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero c0 (w747348 k)), ?_, ?_,
    fun β => ?_⟩
  · rw [eval_prod, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k t => by simpa only [eval_sub, eval_mul, eval_C, eval_X] using w462446 k (Finset.ne_of_mem_erase t)
  · rw [w176455 i 0 (w209388 1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), map_mul, map_mul, map_prod, map_prod,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Option.elim, mul_one, mul_zero, zero_sub]
    exact congrArg₂ _ (by rw [p2]; simp only [map_mul, map_neg]; ring) (Finset.prod_congr rfl fun k _ => by
      rw [p1, w583709]; simp only [map_mul, map_neg]; ring)
  · rw [w176455 i _ (w209388 β), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    simp only [Option.elim]
    rw [p2, sub_self, map_zero, add_zero, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod, mul_right_comm _ _ (z k₀ β), map_mul C, map_prod, mul_assoc (C _), ← Finset.prod_mul_distrib,
      ← mul_assoc, ← map_mul, map_mul (z k₀), ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, p1, w583709 k i, map_mul]; ring)
theorem w145165 [IsLocalRing A] (D : A[X][X]) {u F F' : Fin r → A} {μ : ℕ} (d : IsUnit (w779333 r (D.derivative.eval (v132842 u)) μ).det)
    (a : residue A ∘ F = residue A ∘ u) (a' : residue A ∘ F' = residue A ∘ u) (b : D.eval (v132842 F) = 0)
    (b' : ∀ j : Fin r, (D.eval (v132842 F')).coeff (μ + j) = 0) : F' = F := by
  have l : Ideal.span (Set.range (F' - F)) ≤ maximalIdeal A :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.1 (congrFun (a'.trans a.symm) j))
  have e := w596958 D l (fun j => Ideal.Quotient.eq.1 (congrFun a j)) (fun j => Ideal.subset_span ⟨j, rfl⟩) μ
  simp only [add_sub_cancel, b, b', coeff_zero, sub_self, zero_sub, neg_mem_iff, mul_comm _ (maximalIdeal A)] at e
  refine sub_eq_zero.1 (funext fun j => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Submodule.fg_span
    (Set.finite_range (F' - F))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (maximalIdeal_le_jacobson _)).le
      (Ideal.subset_span ⟨j, rfl⟩))
  rw [show (F' - F) j = ((w779333 r (D.derivative.eval (v132842 u)) μ)⁻¹ *ᵥ w779333 r (D.derivative.eval (v132842 u)) μ *ᵥ (F' - F)) j by
    rw [mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec], mulVec, dotProduct]
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (e k)
theorem v709014 {Y : (A →+* V) → Prop} (w119351 : ¬ IsUnit (p : V)) (p0 : (p : V) ≠ 0) (d : ∀ f, ¬ (p : A) ∣ f → ∃ y, Y y ∧ IsUnit (y f))
    (a : ℕ) (f : A) (h : ∀ y, Y y → (p : V) ^ a ∣ y f) : (p : A) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨f, rfl⟩ : (p : A) ∣ f := by_contra fun c => (d f c).elim fun y t =>
      w119351 (isUnit_of_dvd_unit ((dvd_pow_self _ a.succ_ne_zero).trans (h y t.1)) t.2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih f fun y t => (mul_dvd_mul_iff_left p0).1 (by simpa only [pow_succ', map_mul, map_natCast] using h y t))
theorem w103319 {𝒳 : Set (R →+* V)} (hp : p.Prime) (w510753 : IsRegular (p : R)) [IsHausdorff (Ideal.span {(p : R)}) R] (P : Prime (p : R))
    (w119351 : ¬ IsUnit (p : V)) (w379032 : ι.Finite) (w368920 : (Localization.awayMap ι p).Etale) (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0)
    (d : ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) (u : ∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ w309457 i ι g F₀ x') :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S), IsRegular (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S →
    IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → w309457 i ι g F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F) := by
  have := w029216 P w510753
  have p0 : (p : V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have nd : ∀ {a b : R}, ¬ (p : R) ∣ a → ¬ (p : R) ∣ b → ¬ (p : R) ∣ a * b := fun a b c => (P.dvd_or_dvd c).elim a b
  obtain ⟨h₀, h0, w965044, hΔ⟩ := w269196 (κ := Option (Fin r)) (V := V) ι hp.ne_zero w379032 w368920
  obtain ⟨k, h₁, rfl, h1⟩ := (w962166 (π := (p : R))).2 h₀ h0
  obtain ⟨Δ, w534402⟩ : ∃ Δ : B → _, ∀ β, Δ β = w965044 fun q => q.elim (g i * β) g := ⟨_, fun _ => rfl⟩
  have PT := fun (x : R →+* V) m (t : IsUnit (x h₁)) => have c : x (p ^ k * h₁) ≠ 0 := by simp [p0, t.ne_zero]
    (hΔ x c).elim fun _ a => a.elim fun _ a => a.elim fun z a => v749107 c a.1 a.2.1 (Δ := Δ) (fun β => w534402 β ▸ a.2.2 _) n (u x m)
  have w401937 : ∀ x : R →+* V, w066881 x (w063846 i (.id R) 0 (Δ 1)) = w063846 i x 0 (Δ 1) := fun x => by rw [w040271, Polynomial.map_zero]; rfl
  obtain ⟨a, D, e, d0⟩ : ∃ a D, w063846 i (.id R) 0 (Δ 1) = C (C (p : R)) ^ a * D ∧ ¬ C (C (p : R)) ∣ D :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 fun c => by
      obtain ⟨x, m, t⟩ := d h₁ h1
      obtain ⟨-, F, W, γ, -, -, -, -, w586492, w579066, e, -⟩ := PT x m t
      simp only [← map_pow, C_dvd_iff_dvd_coeff] at c
      rw [← w401937, show w063846 i (.id R) 0 (Δ 1) = 0 from ext fun a => ext fun b => w962166.1 _ fun k => c k a b, map_zero] at e
      exact mul_ne_zero (by simpa) (mul_ne_zero (X_sub_C_ne_zero _) fun o => w579066 (by simp [o])) e.symm).exists_eq_pow_mul_and_not_dvd⟩
  simp only [C_dvd_iff_dvd_coeff, not_forall] at d0
  obtain ⟨a1, a2, d0⟩ := d0
  have PT : ∀ x ∈ 𝒳, IsUnit (x h₁) → ∃ (x' : B →+* V) (F : Fin r → V), x'.comp ι = x ∧ w309457 i ι g F₀ x' ∧
      (∀ j, x' (g j) = x' (g i) * F j) ∧ residue V ∘ F = residue V ∘ x ∘ F₀ ∧ (w066881 x D).eval (v132842 F) = 0 ∧
      (IsUnit (x ((D.coeff a1).coeff a2)) → ((w066881 x D).derivative.eval (v132842 F)).map (residue V) ≠ 0) ∧
      ∀ β, (w063846 i x (v132842 F) (Δ β)).coeff 1 = C (p ^ a * x' β) * (w066881 x D).derivative.eval (v132842 F) := fun x m t => by
    obtain ⟨x', F, W, γ, w747348, w583709, w462446, w810668, w586492, w579066, o, w623347⟩ := PT x m t
    rw [← w401937, e, map_mul, show w066881 x (C (C (p : R)) ^ a) = C (C ((p : V) ^ a)) by simp] at o
    have w802905 := congrArg (fun E => E.derivative.eval (v132842 F)) o
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, sub_zero, one_mul, eval_mul,
      eval_add, eval_C, eval_sub, eval_X, sub_self, add_zero] at w802905
    refine ⟨x', F, w747348, w583709, w462446, w810668, (mul_eq_zero_iff_left (C_ne_zero.2 (pow_ne_zero a p0))).1 (by
      simpa only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] using congrArg (eval (v132842 F)) o),
      fun c z => w579066 ?_, fun β => by rw [w623347, map_mul, map_mul, mul_right_comm, ← w802905, mul_right_comm]⟩
    obtain ⟨w, hw⟩ : γ ∣ p ^ a := c.dvd_mul_right.1 ⟨_, by
      simpa only [coeff_C_mul, coe_mapRingHom, coeff_map] using congrArg (fun E => (E.coeff a1).coeff a2) o⟩
    rw [hw, map_mul, mul_assoc] at w802905
    rw [← mul_left_cancel₀ (C_ne_zero.2 w586492) w802905, Polynomial.map_mul, z, mul_zero]
  have := (Ideal.span_singleton_prime P.1).2 P
  have q0 : (D.derivative.eval (v132842 F₀)).map (Ideal.Quotient.mk (.span {(p : R)})) ≠ 0 := fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 d0)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, -, o, -⟩ := PT x m t.1
    refine o t.2 (ext fun j => ?_)
    obtain ⟨w, hw⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) c))
    rw [← w081045, b, w081045, w081045, coeff_map, coeff_map, hw, map_mul, map_mul, map_natCast x, (residue_eq_zero_iff _).2 w119351,
      zero_mul, coeff_zero]
  have w465394 : ∀ j, (p : R) ∣ (D.eval (v132842 F₀)).coeff j := fun j => by_contra fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 c)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, o, -⟩ := PT x m t.1
    refine (residue_ne_zero_iff_isUnit _).2 t.2 ?_
    rw [← coeff_map, ← coeff_map, ← w201548, ← w201548, ← b, w201548, o]; simp
  have w087246 := w924723 (r := r) q0
  rw [← leadingCoeff_ne_zero, leadingCoeff, coeff_map] at q0
  rw [← w793069] at w087246
  generalize natDegree (R := R ⧸ Ideal.span {(p : R)}) _ = μ at q0 w087246
  refine ⟨_, nd h1 (nd (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 w087246) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q0)),
    fun S _ η ⟨w398963, _⟩ t w398810 => ?_⟩
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, w793069, ← coeff_map, ← w081045] at t
  obtain ⟨w, ⟨w247127, w187560⟩, -⟩ := w370214 (I := .span {(p : S)}) (fun w j => ((w066881 η D).eval (v132842 (η ∘ F₀ + w))).coeff (μ + j.1)) t.2.1
    (fun j => by rw [add_zero, w201548, coeff_map]; exact w729517 η (Ideal.mem_span_singleton.2 (w465394 _))) fun k v z b c j => by
      simpa only [add_assoc, ← pow_succ] using! w596958 (w066881 η D) (Ideal.pow_le_self k.succ_ne_zero) (u := η ∘ F₀ + v)
        (fun j => by simpa using b j) c μ j
  replace w247127 : ∀ j, (η ∘ F₀ + w) j - η (F₀ j) ∈ Ideal.span {(p : S)} := by simpa using w247127
  generalize η ∘ F₀ + w = F at w247127 w187560
  obtain ⟨v, w573381⟩ : IsUnit (((w066881 η D).derivative.eval (v132842 F)).coeff μ) := by
    simpa using w329248 t.2.2 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (.span {(p : S)})
      (((w066881 η D).derivative.eval (v132842 F)).coeff μ) = Ideal.Quotient.mk _ (((w066881 η D).derivative.eval (v132842 (η ∘ F₀))).coeff μ) by
        rw [← coeff_map, ← coeff_map, ← w081045, ← w081045]; congr 3
        exact congrArg v132842 (_root_.funext fun j => Ideal.Quotient.eq.2 (w247127 j))))
  have : ∀ y : S →+* V, y.comp η ∈ 𝒳 → ∃ x' : B →+* V, x'.comp ι = y.comp η ∧ w309457 i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * y (F j)) ∧
      ∀ β, y (((w063846 i η (v132842 F) (Δ β)).coeff 1).coeff μ) = p ^ a * (x' β * y v) := fun y m => by
    obtain ⟨x', F', w747348, w583709, w462446, w810668, w623347, -, w355749⟩ := PT _ m (t.1.map y)
    have c : w066881 (y.comp η) D = w066881 y (w066881 η D) := by simp [Polynomial.map_map, mapRingHom_comp]
    rw [c] at w623347 w355749
    obtain rfl : y ∘ F = F' := w145165 _ (u := y ∘ η ∘ F₀) (μ := μ) (by rw [w081045, ← w793069]; exact t.2.1.map y) w810668
      (funext fun j => Ideal.Quotient.eq.2 ((Ideal.span_singleton_le_iff_mem _).2 w119351 (map_sub y _ _ ▸ w729517 y (w247127 j)))) w623347
      fun j => by rw [w201548, coeff_map, congrFun w187560 j]; exact map_zero y
    refine ⟨x', w747348, w583709, w462446, fun β => ?_⟩
    have := w355749 β
    rw [w081045, ← w179338, ← w040271, coe_mapRingHom (mapRingHom y), coeff_map, coe_mapRingHom y] at this
    rw [← coeff_map, this, coeff_C_mul, coeff_map, w573381, mul_assoc]
  choose x' c1 c2 w915672 w905775 using this
  choose c hc using fun β => v709014 w119351 p0 w398810 a _ fun y m => ⟨_, w905775 y m β⟩
  have w660904 : ∀ y m β, y (v⁻¹.1 * c β) = x' y m β := fun y m β => by
    have := w905775 y m β
    rw [hc, map_mul, map_pow, map_natCast] at this
    rw [map_mul, mul_left_cancel₀ (pow_ne_zero a p0) this, mul_left_comm, ← map_mul, v.inv_mul, map_one, mul_one]
  have ex : ∀ {f f' : S}, (∀ y : S →+* V, y.comp η ∈ 𝒳 → y f = y f') → f = f' := fun o => sub_eq_zero.1 (w962166.1 _ fun k =>
    v709014 w119351 p0 w398810 k _ fun y m => by rw [map_sub, o y m, sub_self]; exact dvd_zero _)
  obtain ⟨s, hs⟩ : ∃ s : B →+* S, ∀ β, s β = v⁻¹.1 * c β := ⟨
    { toFun β := v⁻¹.1 * c β
      map_one' := ex fun y m => by rw [w660904 y m, map_one, map_one]
      map_mul' _ _ := ex fun y m => by rw [w660904 y m, map_mul (x' y m), map_mul y, w660904 y m, w660904 y m]
      map_zero' := ex fun y m => by rw [w660904 y m, map_zero, map_zero]
      map_add' _ _ := ex fun y m => by rw [w660904 y m, map_add (x' y m), map_add y, w660904 y m, w660904 y m] }, fun _ => rfl⟩
  simp only [← hs] at w660904
  have T : ∀ β, (p : S) ^ a * v.1 * s β ∈ η.range ⊔ Subring.closure (Set.range F) := fun β => by
    rw [hs, mul_assoc, v.mul_inv_cancel_left, ← hc]
    have := w040271 i (Subring.subtype _) (η.codRestrict (η.range ⊔ Subring.closure (Set.range F)) fun z =>
      le_sup_left (a := η.range) ⟨z, rfl⟩) (v132842 fun j => ⟨F j, le_sup_right (a := η.range) (Subring.subset_closure ⟨j, rfl⟩)⟩) (Δ β)
    rw [w179338] at this
    rw [show w063846 i η (v132842 F) (Δ β) = _ from this.symm, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]
    exact Subtype.prop _
  exact ⟨s, F, RingHom.ext fun z => ex fun y m => (w660904 y m _).trans (DFunLike.congr_fun (c1 y m) z), fun j => ⟨ex fun y m => by
    rw [map_mul, w660904 y m, w660904 y m, w915672], Ideal.mem_span_singleton.1 (w247127 j)⟩, fun y m => (RingHom.ext (w660904 y m) : y.comp s = _) ▸ c2 y m,
    _, by simpa using T 1, (w398963.pow a).mul v.isRegular, T⟩

end w581521.w568236
