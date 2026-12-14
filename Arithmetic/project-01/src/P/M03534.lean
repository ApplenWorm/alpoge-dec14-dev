import P.M85682

set_option autoImplicit false
noncomputable section
namespace w675311.w643057
open MvPolynomial
variable {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin N) (Fin N) A) (F : w572068 s N A)
theorem v122109 : w547636 1 F = F := by
  have : (fun q => ∑ j, C ((1 : Matrix (Fin N) (Fin N) A) q.2 j) * X (q.1, j) : v973332 s N → w572068 s N A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [w547636, this, aeval_X_left_apply]
theorem mul : w547636 h (w547636 g F) = w547636 (g * h) F := by
  rw [w547636, w547636, w547636, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem v888293 (a : A) : w547636 g (C a * F) = C a * w547636 g F := by rw [w547636, w547636, map_mul, algHom_C, algebraMap_eq]
theorem w800665 {α : v973332 s N →₀ ℕ} : α ∈ w141595 s N d ↔ ∀ l, ∑ i, α (l, i) = d := by
  rw [w141595, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  refine and_iff_right_of_imp fun e => ⟨?_, Finset.subset_univ _⟩
  rw [Fintype.sum_prod_type]
  simp [e]
def wt (l : Fin (s + 1)) (q : v973332 s N) : ℕ := if q.1 = l then 1 else 0
theorem w987732 (l : Fin (s + 1)) (α : v973332 s N →₀ ℕ) : Finsupp.weight (wt l) α = ∑ i, α (l, i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype α (fun i c => c • wt l i) fun _ => zero_smul _ _, Fintype.sum_prod_type, Finset.sum_comm]
  simp [wt]
variable {F} in
theorem w111498 : w294144 d F ↔ ∀ l, F.IsWeightedHomogeneous (wt l) d :=
  ⟨fun H l α n => (w987732 l α).trans (w800665.1 (H (mem_support_iff.2 n)) l), fun H α n => w800665.2 fun l => (w987732 l α).symm.trans (H l (mem_support_iff.1 n))⟩
variable {F} in
theorem v764731 (H : w294144 d F) : F.IsHomogeneous ((s + 1) * d) := fun α n => by
  have := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (H (mem_support_iff.2 n))).1).1
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one α).symm.trans ((Finsupp.degree_eq_sum α).trans this)
theorem hom (H : w294144 d F) : w294144 d (w547636 g F) := w111498.2 fun l => by
  rw [w547636, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun α n => ?_
  rw [← w111498.1 H l (mem_support_iff.1 n), Finsupp.weight_apply]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun q _ => IsWeightedHomogeneous.pow
    (IsWeightedHomogeneous.sum _ _ (wt l q) fun j _ => IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X A (wt l) (q.1, j)) _) _) _
theorem w479638 (a : A) (H : F.IsHomogeneous d) : w547636 (a • g) F = C (a ^ d) * w547636 g F := by
  have e : ∀ q : v973332 s N, ∑ j, C ((a • g) q.2 j) * X (q.1, j) = C a * ∑ j, C (g q.2 j) * (X (q.1, j) : w572068 s N A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [w547636, w547636, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem w664255 (H : F.IsHomogeneous d) : w393319 1 F = C (d : A) * F := by
  have := H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type, nsmul_eq_mul] at this
  rw [map_natCast, ← this, w393319]
  simp [Matrix.one_apply, apply_ite C]
theorem v325187 (x : w141595 s N d → A) (α : w141595 s N d) : (w770926 x).coeff α.1 = x α := by
  rw [w770926, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right fun e => o (Subtype.ext e)]) (by simp), coeff_monomial, ite_eq_left rfl]
theorem w187845 (x : w141595 s N d → A) : w294144 d (w770926 x) := fun α n => by_contra fun o => mem_support_iff.1 n (by
  rw [w770926, coeff_sum]
  exact Finset.sum_eq_zero fun β _ => by rw [coeff_monomial, ite_eq_right fun e : β.1 = α => o (e ▸ β.2)])
theorem w357546 (H : w294144 d F) : w770926 (fun α : w141595 s N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun α => by
  by_cases o : α ∈ w141595 s N d
  · exact v325187 _ ⟨α, o⟩
  · have p : α ∉ (w770926 fun α : w141595 s N d => F.coeff α.1).support := Finset.notMem_mono (w187845 fun α : w141595 s N d => F.coeff α.1) o
    have q : α ∉ F.support := Finset.notMem_mono H o
    rw [notMem_support_iff.1 p, notMem_support_iff.1 q]
theorem v113546 {δ δ₀ : w572068 s N A → w572068 s N A} (y : v973332 s N → w572068 s N A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have e : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : w572068 s N A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, e, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem w466165 (l : Fin (s + 1)) (j : Fin N) : pderiv (l, j) (w547636 g F) = ∑ i, C (g i j) * w547636 g (pderiv (l, i) F) := by
  refine (v113546 F (δ := pderiv (l, j)) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l' _ o => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg (· * w547636 g (pderiv (l, i) F)) (show pderiv (l, j) (∑ b, C (g i b) * X (l, b) : w572068 s N A) = C (g i j) from ?_)
    rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.snd e), mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
  · rw [map_sum, Finset.sum_eq_zero fun b _ => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.fst e), mul_zero], zero_mul]
theorem v182749 (f : A →+* B) : map f (w547636 g F) = w547636 (g.map f) (map f F) := by
  rw [w547636, w547636, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem w741975 (f : A →+* B) : map f (w393319 Y F) = w393319 (Y.map f) (map f F) := by
  simp only [w393319, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem w713064 (f : A →+* B) (I : Fin N × Fin N → v973332 s N →₀ ℕ) : w141780 I (map f F) = (w141780 I F).map f := Matrix.ext fun q r => by
  simp only [w141780, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_sum, map_mul, map_X, pderiv_map]
theorem w878027 (f : A →+* B) (φ : MvPolynomial (v973332 s N →₀ ℕ) ℤ) : w080660 (map f F) φ = f (w080660 F φ) := by
  rw [w080660, w080660, map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem co (I : Fin N × Fin N → v973332 s N →₀ ℕ) (q : Fin N × Fin N) : (w393319 Y F).coeff (I q) = ∑ r, w141780 I F q r * Y r.1 r.2 := by
  simp only [w393319, w141780, Matrix.of_apply, Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _), Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
theorem v121055 (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : v973332 s N →₀ ℕ) : (w547636 g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := v182749 (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show w547636 g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : w393319 Y (w547636 g F) = ∑ l, ∑ i, ∑ b, C ((g * Y) i b) * (X (l, b) * w547636 g (pderiv (l, i) F)) := Finset.sum_congr rfl fun l _ => by
  simp only [w466165, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X (l, b) * w547636 g (pderiv (l, i) F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
theorem w032096 : w547636 g (w393319 Y F) = ∑ l, ∑ i, ∑ b, C ((Y * g) i b) * (X (l, b) * w547636 g (pderiv (l, i) F)) := by
  simp only [w547636, w393319, map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem w685942 (α : v973332 s N →₀ ℕ) : (w814801 D F).coeff α = D (F.coeff α) := by
  rw [w814801, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, ite_eq_left rfl]
theorem w947723 (p q : w572068 s N A) (α : v973332 s N →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem w107538 {Δ : w572068 s N A → w572068 s N A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (w547636 g F) = w547636 g (Δ F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * w547636 g (pderiv (l, i) F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [w947723, H, H, H, w947723, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [w947723, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have w097175 : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (w097175 _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := w097175 0
  refine (v113546 F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [show Δ (∑ j, C (g i j) * X (l, j)) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
theorem all : w800738 := fun _ _ _ _ F =>
  ⟨v122109 F, fun g h => mul g h F, fun a g => v888293 g F a, fun _ H => ⟨fun g => hom g F H, fun a g => w479638 g F a (v764731 H), w664255 F (v764731 H), w357546 F H⟩, fun _ x => ⟨w187845 x, v325187 x⟩,
    fun _ _ f => ⟨fun g => v182749 g F f, fun Y => w741975 Y F f, w713064 F f, w878027 F f, fun _ H => (support_map_subset f F).trans H⟩, fun Y => co Y F,
    fun g Y => by rw [ac, w032096, Units.inv_mul_cancel_right], fun S g => v121055 g F S, fun _ _ _ D => ⟨w685942 F D, fun _ H α n => H (mem_support_iff.2 fun e => mem_support_iff.1 n (by rw [w685942, e, map_zero])),
      fun g => w107538 g F D fun p => w685942 p D, fun g => by rw [w107538 g.val F D fun p => w685942 p D, ac, Units.mul_inv_cancel_left]; rfl⟩⟩
end w675311.w643057
