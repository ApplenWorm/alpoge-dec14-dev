import P.M67319
import P.M95374
import P.M07431
import P.M15439

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w617357
open Matrix Polynomial v747052 w926680.A Topology
open W (w039537 w093127 w997872 Pair)
open NormedSpace (exp)
variable {D : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z A B : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {g h : w427199 D.n ℝ} {x y : w295602 D.n ℝ}
def w040329 : w427199 m ℝ →ₐ[ℝ] w427199 m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem w784795 : Function.Injective (w040329 (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem w322342 (σ : ℂ →+* ℂ) (c : w427199 m ℚ) : (w040329 (w093127 c)).map σ = w040329 (w093127 c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem w141811 (v : w295602 m ℂ) : w040329 A *ᵥ star v = star (w040329 A *ᵥ v) := funext fun i => by simp [w040329, mulVec, dotProduct]
theorem w783929 (v : w295602 m ℝ) : w040329 A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [w040329, mulVec, dotProduct]
theorem w666387 (c : w427199 m ℚ) : (w040329 (w093127 c)).rank = c.rank ∧ (w093127 c).rank = c.rank :=
  ⟨LT.M.w112382 (algebraMap ℚ ℂ) c, LT.M.w112382 (algebraMap ℚ ℝ) c⟩
theorem v857391 {U : w427199 m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → w427199 m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, w071842 (w040329 A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, w040329 A *ᵥ v = l • v → w040329 u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : w040329 (aeval A Q) = aeval (w040329 A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), w784795 ?_⟩, fun l a b v w => by rw [c, w267604 w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def v708981 : w295602 D.n ℝ →ₗ[ℝ] w427199 m ℂ := w040329.toLinearMap ∘ₗ w258383 ρ
variable (ρ z y) in
def w579530 : Set (w427199 m ℂ) := {T ∈ Set.range (v708981 ρ) | Commute (w040329 (w269734 ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem w986238 (i) : Commute (w093127 (e i)) (w093127 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm w735801
theorem v482476 (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (w890894 p u).2.1
theorem v179057 (u : Lift ρ ψ a g A) {i} (h : B * A = A * w093127 (e i)) : Bᵀ * w093127 ψ = w093127 ψ * B := by
  refine (v482476 p u).mul_right_cancel (((isUnit_transpose A).2 (v482476 p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, w473332, w364151] using congrArg w735801 (p.inv i).2.2.2.2.1
theorem v817048 (i) (v : w295602 D.n ℝ) : Commute (v647467 ρ (w093127 (1 + t i) *ᵥ v)) (w093127 (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (w093127 (e i)) ∘ₗ w258383 ρ)
    (LinearMap.mulLeft ℝ (w093127 (e i)) ∘ₗ w258383 ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (w093127 (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) w735801
  rwa [← w364151, w894227] at this
theorem v989340 (hy : y ∈ D.X) (w514042 : ∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0) (x : w295602 D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (v647467 ρ (w i)) (w093127 (e i))) ∧ Commute (v647467 ρ k) (w269734 ρ z y) := by
  have top : LinearMap.range (w093127 (1 + t 0)).mulVecLin ⊔ LinearMap.range (w093127 (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, w085608, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.w084195 (R := ℝ) (L.w915505 hy)
    obtain ⟨v, w573381⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have w600593 : ∀ x, φ x = x ⬝ᵥ w825663 D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [w573381, dotProduct]
    have k : ∀ M : w427199 D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ w825663 D.L ℝ *ᵥ v = x ⬝ᵥ w825663 D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← w600593, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine w085608 (LinearMap.ext fun x => ?_)
    rw [w600593, w514042 v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (w093127 (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.w519622, L.w519622, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : w093127 (t i) * w093127 (t i) = 1 := by rw [w364151, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (w093127 (t i) *ᵥ x) = w093127 (t i) * ad D.L ℝ x * w093127 (t i) := fun x => by
        rw [show w093127 (t i) * ad D.L ℝ x = ad D.L ℝ (w093127 (t i) *ᵥ x) * w093127 (t i) from L.w381899 (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.w891079, L.w891079, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [w364151, ← map_one w735801, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨v817048 p 0 u, v817048 p 1 v⟩, w544379 p (w220290 p _) (sub_eq_zero.1 ((w159196 p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.w915505 hy).1, add_neg_cancel, zero_mulVec, w698773, map_zero]
theorem w730435 (k : v010796 ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : w295602 m ℝ} (h : w093127 a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (w093127 a *ᵥ v) ⬝ᵥ (w093127 ψ * w961203 ρ z y) *ᵥ v = -(v ⬝ᵥ (w093127 ψ * w961203 ρ z y) *ᵥ w093127 a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, w161975 p, neg_mul, mul_assoc,
      (w175835 p (.refl _) (w220290 p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem w006465 (hy : y ∈ D.X) (u : g ∈ w997872 D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ w040329 B ∈ Submonoid.closure (exp '' w579530 ρ z y) := by
  refine w346857 (P := fun g => ∃ B, Lift ρ ψ a g B ∧ w040329 B ∈ Submonoid.closure (exp '' w579530 ρ z y)) ((v424036 D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨w428869, one_mulVec _⟩ (((w258383 ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (v807956 (w269734 ρ z y))) (fun g a x o b => ?_) ⟨1, v653947, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (w269734 ρ z y) (v647467 ρ x) := o (by
    have := w046691 p (w029953 p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (w269734 ρ z y) (v647467 ρ x) → w040329 (exp (v647467 ρ x)) ∈ Submonoid.closure (exp '' w579530 ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map w040329⟩,
      (NormedSpace.map_exp w040329 w040329.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, v438869 (w029953 p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.w846479, mul_eq_one_comm.1 (L.w755093 (ad D.L ℝ x)), one_mul] using v438869 (w029953 p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [w698773, map_neg]; exact c.neg_right)) v⟩⟩
theorem v233583 (hy : y ∈ D.X) (ty : ∀ i, w039537 (t i) y = y) (w514042 : ∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → w427199 m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, w071842 (w040329 (w093127 a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (w040329 (w269734 ρ z y) * (P l₀ * w040329 (w093127 (e i)))).trace ≠ (w040329 (w269734 ρ z y) * (P l₀ * w040329 (w093127 (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' w579530 ρ z y), Commute B (w040329 (w093127 a)) → ∃ v, v ≠ 0 ∧
      w040329 (w093127 a) *ᵥ v = l • v ∧ w040329 (w093127 (e i)) *ᵥ v = v ∧ w040329 (w269734 ρ z y) *ᵥ v = ε • v ∧ w040329 (w093127 (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have w221971 : ∀ i, w040329 (w093127 (e i)) * w040329 (w093127 (e i)) = w040329 (w093127 (e i)) := fun i => by rw [← map_mul, w364151, ← map_mul, (p.inv i).2.2.2.1]
  have w855738 := fun l h i => (hs l h).1.w067924 ((w986238 p i).map w040329)
  have id : ∀ l ∈ s, ∀ i, P l * w040329 (w093127 (e i)) * (P l * w040329 (w093127 (e i))) = P l * w040329 (w093127 (e i)) := fun l h i => by
    rw [(w855738 l h i).mul_mul_mul_comm, w221971, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * w040329 (w093127 (e i))).map σ = P l' * w040329 (w093127 (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, w322342, ((hs l h).1.map σ (w322342 σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * w040329 (w093127 (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (w666387 _).1, ← w902978 (w221971 i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (w040329 _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [w902978 (id l h i), w902978 (id l' h' i), ← k, LT.M.w112382]
  have w022695 : ∀ i, Commute (w269734 ρ z y) (w093127 (e i)) := fun i => (w544379 p (w986238 p i) (by
    have := (v817048 p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [w364151 (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show w735801 (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (w093127 a) → Commute T (w093127 (e i)) → Commute (w040329 T) (P l * w040329 (w093127 (e i))) := fun l h i T u v =>
    ((hs l h).1.w067924 (u.map w040329)).mul_right (v.map w040329)
  have ja := (w544379 p (.refl _) (w220290 p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := w684590 (v708981 ρ) (fun x y => ⟨_, (congrArg w040329 (w159196 p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (w040329 (v647467 ρ _)).map σ = w040329 (v647467 ρ _); rw [w126567, w322342]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := w040329 (w269734 ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := w524161 (S := w579530 ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (w022695 i)) (by
      rw [← (w855738 l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show w269734 ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (w022695 _)) fun B b => V (cp l₀ h₀ _ _ ja (w022695 _)) (cp l₀ h₀ _ _ ja (w022695 _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := v989340 p hy w514042 x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (w220290 p _) (u _), v.map w040329,
        cp l₀ h₀ _ _ (w220290 p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (w855738 l h i).eq, ← mul_assoc, w221971]
  · rwa [← (w855738 l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.w067924 c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end w581521.w569026.w617357
