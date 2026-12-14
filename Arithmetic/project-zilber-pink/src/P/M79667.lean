import P.M06523

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w449706
open Matrix w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026.w708367 Submodule
open w240050.w620167 (w823596 w347119 v959090 w287158)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 w056596)
open N.A (w553413 w111766 w857025)
open N.w931005 (w374330 v401834 w128473)
open NormedSpace (exp)
open scoped N.w931005
section
variable {D₀ D H : w063846} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : w427199 D.n ℚ} {A₀ B₀ : w427199 D₀.n ℚ}
theorem w246276 {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem v857391 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem v745273 {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := w246276 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem v833398 {n : ℕ} {V : Submodule ℝ (w295602 n ℝ)} {A : w427199 n ℝ} {x : w295602 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (w287158 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem w053672 (s : v699051 D) : D.w107538 ⊤ = ⊤ := (s.2 (D.w107538 ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (w128633 D.mem (w246276 fun z => (w776037 e _ w889875 z w889875).trans (zero_mulVec z).symm))
theorem v343061 (s : v699051 D) {K : w508236 D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ w398963 K) (v : w295602 D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ w240050.w620167.v424036 D, ad D.L ℝ Z *ᵥ v ∈ w398963 K := fun Z => (span_le (p := (w398963 K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => v833398 fun t => h _ (by rw [← w758509]; exact w421469 _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ w240050.w620167.v424036 D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ w240050.w620167.v424036 D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, w240050.w620167.v714870 (w729349 x) m, by rw [w691207, w717446]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span w347119, rfl⟩)) i)
  refine span_le.2 ?_ ((w053672 s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (w717446 φ _ v ▸ w990276.1 (w691207 (L := D.L) x ▸ a _ v m) φ :)
theorem w105234 (s : v699051 D₀) (h : ∀ z, ∃ B : w427199 D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  w246276 fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem w084680 (s : v699051 D) (w : ω ∈ w137743 D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (w105234 s (fun z => ⟨_, w z⟩) z e)
def w176785 (D : w063846) : Subalgebra ℚ (w427199 D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem v015092 : ω ∈ w176785 D ↔ ω ∈ w137743 D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem w040872 (a : A ∈ w137743 D) (b : B ∈ w137743 D) : A * B ∈ w137743 D := v015092.1 (mul_mem (v015092.2 a) (v015092.2 b))
theorem w042137 (a : A ∈ w137743 D) (b : B ∈ w137743 D) : A - B ∈ w137743 D := v015092.1 (sub_mem (v015092.2 a) (v015092.2 b))
theorem v439092 : 1 ∈ w137743 D := v015092.1 (one_mem _)
theorem w314679 {V : w508236 D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : w427199 D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : w427199 D.n ℚ, Aᵀ * w825663 D.L ℚ = w825663 D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b w747348 w583709 using fun i => w582146 V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (w747348 i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (w583709 i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => w246276 fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem v532100 (s : v699051 D) : ∃ (x : w295602 D.n ℚ) (π : w427199 D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ w137743 D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ w137743 D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ w825663 D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact w084195 (R := ℚ) D.mem ((congrArg det (w307637 (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, w198395 v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, w951349 s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, w042049⟩ := w314679 (V := (w176785 D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (w084680 s (v015092.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, v015092.2 fun z => Commute.units_inv_left (v015092.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (w708367.v276023 (v015092.1 w)).w825663, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => w042049 ω ω (w708367.v276023 w).w825663 (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (w176785 D).mul_mem (v015092.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (w176785 D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨v015092.1 a.1, a.2⟩⟩
theorem w346857 {P : w427199 D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ w997872 D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (w239370 p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (w305471 (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (w239370 (w745806 (w167517 p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, w846479, w426225, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) w428869 m o
theorem w148765 {a b : ℕ} : Function.Injective (w343542 : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem w054344 {g P : w427199 D.n ℝ} (m : g ∈ w997872 D) (p : w823596 D P) : P * g = g * P :=
  w346857 (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem w344716 (m : w093127 A ∈ w997872 D) : ∀ ω ∈ w137743 D, ω * A = A * ω := fun _ w => w148765 (by rw [w932100, w932100]; exact w054344 m (w234448 w))
variable (ι A₀ A) in
def w060009 : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ w137743 D, ω * A = A * ω
theorem w060009.v122109 : w060009 ι 1 1 := ⟨by simp, by simp⟩
theorem w060009.mul (a : w060009 ι A A₀) (b : w060009 ι B B₀) : w060009 ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem w060009.add (a : w060009 ι A A₀) (b : w060009 ι B B₀) : w060009 ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem w060009.v121055 (a : w060009 ι A A₀) (b : w060009 ι B B₀) : w060009 ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem w060009.smul (a : w060009 ι A A₀) (c : ℚ) : w060009 ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem w060009.v481252 (a : w060009 ι A A₀) (w : ω ∈ w137743 D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : w748115 D₀ D ι N X)
include b
theorem w060009.ad (x) : w060009 ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem w060009.eq (a : w060009 ι A A₀) (c : w060009 ι B B₀) (e : A₀ = B₀) : A = B := v584265 b a.2 c.2 (by rw [a.1, c.1, e])
theorem w060009.w067924 (s₀ : v699051 D₀) (a : w060009 ι A A₀) : ∀ ω ∈ w137743 D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := w810760 s₀ b w
  v745273 (v857391.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem w060009.w463762 {C A' B' C' : w427199 D.n ℚ} {C₀ A₀' w949510 C₀' : w427199 D₀.n ℚ} (a : w060009 ι A A₀) (c : w060009 ι B B₀) (d : w060009 ι C C₀) (a' : w060009 ι A' A₀')
    (c' : w060009 ι B' w949510) (d' : w060009 ι C' C₀') (h : ∀ x, A₀ * w581521.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * w581521.ad D₀.L ℚ (w949510 *ᵥ x) * C₀') (x) :
    A * w581521.ad D.L ℚ (B *ᵥ x) * C = A' * w581521.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ w447472 D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ w447472 D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * w581521.ad D.L ℚ (B *ᵥ _) * C = A' * w581521.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.v481252 w, c'.v481252 w, (w708367.v276023 w).ad, (w708367.v276023 w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, w060009.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem w120770 (s₀ : v699051 D₀) (s : v699051 D) (a : w060009 ι A A₀) (h : ∀ ω ∈ w137743 D₀, (ω * A₀).trace = 0) (w : ω ∈ w137743 D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := v452872 s₀ s b
  have tr : ∀ {k} (A : w427199 k ℚ), (w343542 A).trace = A.trace := fun A => by simp [w343542, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, w932100, ← mul_one (w343542 ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (w234448 w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).w603763, Matrix.mul_assoc, w057900 (p i) (S i) (t₀ := w343542 A₀) (by rw [← w932100, a.1, w932100])
    (fun _ => w207129 a.2) (fun _ => w207129 (a.w067924 b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (w343542 A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (w932100 ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (w765029 (S i).pm.1))
theorem w761350 (s₀ : v699051 D₀) (s : v699051 D) {C : w427199 D.n ℚ} {C₀ : w427199 D₀.n ℚ} (a : w060009 ι A A₀) (c : w060009 ι B B₀) (d : w060009 ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := v291750 (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ w447472 D.L ℚ ∘ₗ B.mulVecLin) (w447472 D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (w060009.ad b (B₀ *ᵥ x))
    rw [c.v481252 w, d.v481252 w', (w708367.v276023 w).ad, (w708367.v276023 w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact w120770 b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.w067924 b s₀ ω w, mul_assoc A₀, ← (w708367.v276023 w).ad, mulVec_mulVec, c.w067924 b s₀ ω w, ← mulVec_mulVec, h])
      (w040872 w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : w063846} {l : w427199 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : w295602 D.n ℝ} {q : ℚ}
  {y : w295602 H.n ℝ} {n W : ℕ}
theorem w088065 {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : w343542 (q • A) = (q : ℝ) • w343542 A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem w283705 {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : w343542 (A + B) = w343542 A + w343542 B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem w219879 (D : w063846) : w343542 (w825663 D.L ℚ) = w825663 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w278376 {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • w825663 H.L R * A = q • w825663 H.L R * B) : A = B := v745273 (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (w084195 H.mem)).isUnit))) e
theorem v179057 {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • w825663 H.L R * ψ = φᵀ * w825663 D.L R) {A A' : w427199 D.n R} {B B' : w427199 H.n R} (a : A'ᵀ * w825663 D.L R = w825663 D.L R * A)
    (b : B'ᵀ * w825663 H.L R = w825663 H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := w278376 d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem w028914 {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : w427199 b ℝ} {A' : w427199 a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (w234091.w763171.w477719 (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem w073904 {v : w295602 D.n ℝ} (h : w343542 l *ᵥ v = v) : v ∈ w398963 (LinearMap.eqLocus l.mulVecLin .id) :=
  w990276.2 fun f => (w717446 f l v).symm.trans (congrArg _ h)
theorem w306287 {v : w295602 D.n ℝ} : v ∈ w398963 (LinearMap.range φ.mulVecLin) ↔ ∃ u, w343542 φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, w211200]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, w889875, e⟩⟩
theorem w904604 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : w343542 φ * ad H.L ℝ x = ad D.L ℝ (w343542 φ *ᵥ x) * w343542 φ :=
  (w934931 (W := LinearMap.eqLocus (mulLinearMap ℝ (w343542 φ) ∘ₗ w447472 H.L ℝ) ((mulLinearMap ℝ).flip (w343542 φ) ∘ₗ w447472 D.L ℝ ∘ₗ (w343542 φ).mulVecLin))).2
    (fun x _ => show w343542 φ * ad H.L ℝ _ = ad D.L ℝ (w343542 φ *ᵥ _) * w343542 φ by rw [w506176, w691207, w691207, ← w932100, ← w932100, h]) w889875
variable (D H l φ ψ c q) in
structure w915273 : Prop where
  S : w651324 D l H φ c
  i : D.v463352 D l
  q0 : 0 < q
  k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ
  p : q • w825663 H.L ℚ * ψ = φᵀ * w825663 D.L ℚ
namespace w915273
variable (Y : w915273 D H l φ ψ c q)
include Y
theorem v414535 : ψ * φ = 1 := w278376 Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem v385814 (u) : w343542 ψ *ᵥ w343542 φ *ᵥ u = u := by rw [mulVec_mulVec, ← w932100, Y.v414535, w261683, one_mulVec]
theorem w652130 : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem w460362 : (q : ℝ) • w825663 H.L ℝ * w343542 ψ = (w343542 φ)ᵀ * w825663 D.L ℝ := by rw [← w219879, ← w219879, ← w088065, ← w932100, Y.p, w932100]; rfl
theorem w219224 (u v) : w374330 D (w343542 φ *ᵥ u) v = q * w374330 H u (w343542 ψ *ᵥ v) := by
  change (w343542 φ *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ v = q * (u ⬝ᵥ w825663 H.L ℝ *ᵥ w343542 ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.w460362, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem v451631 (u v) : w343542 φ *ᵥ ⁅u, v⁆ = ⁅w343542 φ *ᵥ u, w343542 φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (w904604 (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem v054026 (u) : ⁅c, w343542 φ *ᵥ u⁆ = 0 := (w934931 (W := LinearMap.ker (N.A.ad c ∘ₗ (w343542 φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (w506176 φ x)).trans (Y.S.hom.2.2 x).2) w889875
theorem v509008 (m : y ∈ H.X) : w343542 φ *ᵥ y + c ∈ D.X ∧ w343542 l *ᵥ (w343542 φ *ᵥ y + c) = w343542 φ *ᵥ y + c := Y.S.w373349.le ⟨y, m, rfl⟩
theorem w020667 {x} (m : x ∈ D.X) (e : w343542 l *ᵥ x = x) : ∃ y ∈ H.X, w343542 φ *ᵥ y + c = x := Y.S.w373349.ge ⟨m, e⟩
theorem all {A : w427199 D.n ℚ} {K : w508236 D.n} (h : ∀ x ∈ w409063 D (w093127 l), ∀ x' ∈ w409063 D (w093127 l), w343542 A *ᵥ x - w343542 A *ᵥ x' ∈ w398963 K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  v343061 Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => w034229.2 (w034229.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.v509008 m) _ (Y.v509008 m')))) u
theorem v725549 : l * φ = φ := w246276 fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => w073904 (by rw [w261683, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem v073874 (u) : w343542 l *ᵥ w343542 φ *ᵥ u = w343542 φ *ᵥ u := by rw [mulVec_mulVec, ← w932100, Y.v725549]
theorem w207706 : w343542 l *ᵥ c = c := by simpa only [mulVec_add, Y.v073874, add_right_inj] using (Y.v509008 w347119).2
theorem v157470 {x x'} (m : x ∈ w409063 D (w093127 l)) (m' : x' ∈ w409063 D (w093127 l)) : x - x' ∈ w398963 (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.w020667 m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.w020667 m'.1 m'.2
  exact w306287.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem v075571 {a x} (e : w343542 l *ᵥ a = a) (m : x ∈ w409063 D (w093127 l)) : ⁅a, x⁆ ∈ w398963 (LinearMap.range φ.mulVecLin) := v833398 fun t => Y.v157470 ⟨by
  rw [← w758509]; exact w421469 _ m.1, (w028914 (by rw [mul_smul_comm, smul_mul_assoc, (w873925 Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * w093127 l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem v138830 {v} (m : v ∈ w398963 (LinearMap.range φ.mulVecLin)) (h : ∀ u, w374330 D (w343542 φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := w306287.1 m
  rw [(w130284 w347119).v253188 (x := b) fun u => by simpa [Y.w219224, Y.v385814, Y.q0.ne'] using h u, mulVec_zero]
theorem w816711 {a} (e : w343542 l *ᵥ a = a) (u) : ⁅a, w343542 φ *ᵥ u⁆ = w343542 φ *ᵥ ⁅w343542 ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.v138830 (sub_mem (w359305 (by
    rintro a e _ ⟨u, rfl⟩
    have e : w343542 l *ᵥ w729349 a = w729349 a := (w506176 l a).trans (congrArg w729349 e)
    exact w663332 (Y.all (fun x m x' m' => w691207 (L := D.L) a ▸ sub_mem (Y.v075571 e m) (Y.v075571 e m')) u)) a (w073904 e) _ (w306287.2 ⟨u, rfl⟩))
    (w306287.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.v451631, ← sub_lie, ← lie_skew, map_neg, ← (w130284 w347119).v308409, ← Y.v451631, Y.w219224, mulVec_sub, Y.v385814, sub_self, map_zero, mul_zero])
theorem w337210 {a} (e : w343542 l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.v138830 (by
    have := sub_mem (w306287.2 ⟨_, (Y.w816711 e H.y₀).symm⟩) (Y.v075571 e (Y.v509008 w347119))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (w130284 w347119).v308409, Y.v054026, map_zero, LinearMap.zero_apply]
theorem w182488 {a} (e : w343542 l *ᵥ a = a) (v) : w343542 ψ *ᵥ ⁅a, v⁆ = ⁅w343542 ψ *ᵥ a, w343542 ψ *ᵥ v⁆ := sub_eq_zero.1 ((w130284 w347119).v253188 fun u =>
  mul_left_cancel₀ Y.w652130 (by
    rw [map_sub, mul_sub, ← Y.w219224, ← neg_neg (w374330 D _ _), ← (w130284 w347119).v308409, Y.w816711 e, Y.w219224, (w130284 w347119).v308409]; ring))
theorem w544219 : w343542 ψ *ᵥ c = 0 := (w130284 w347119).w105234 fun u => by rw [← Y.v385814 u, ← Y.w182488 Y.w207706, Y.v054026, mulVec_zero]
theorem v385319 (v u) : 𝐐[D, w343542 φ *ᵥ y + c] v (w343542 φ *ᵥ u) = q * 𝐐[H, y] (w343542 ψ *ᵥ v) u := by
  rw [w111766.w128473, w111766.w128473, (w530703 D).w456816, add_lie, add_lie, Y.v054026, add_zero, ← Y.v451631, Y.v054026, add_zero, ← Y.v451631, ← mulVec_smul, ← mulVec_add,
    ← (w530703 H).w456816, (w130284 w347119).symm, Y.w219224, (w130284 w347119).symm, mul_neg]
theorem up (d : w921278 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ w812906 H y T) (m' : y ∈ H.X) : w343542 φ *ᵥ u ∈ w812906 D (w343542 φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, w450000, w456038, e⟩ := w528726 d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg w729349 (by simpa using e)).trans (w506176 φ _).symm, by
    rw [Y.v385319, Y.v385814]; exact mul_le_mul (by exact_mod_cast w) b ((w130284 m').w374192 _) W.cast_nonneg⟩
theorem w807418 (d : w921278 W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ w812906 D (w343542 φ *ᵥ y + c) T,
    k • w343542 ψ *ᵥ v ∈ w812906 H y (W ^ 3 * T) := by
  obtain ⟨k, w450000, w456038, e⟩ := w528726 d
  refine ⟨k, Nat.cast_ne_zero.2 w450000.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (w042057 (Y.v509008 m').1 (v := w343542 φ *ᵥ w343542 ψ *ᵥ w059000 _ a) (by rw [Y.v385319, mulVec_sub, Y.v385814, sub_self]; simp)).trans b
  have z := (w130284 m').w374192 (w343542 ψ *ᵥ w059000 _ a)
  rw [Y.v385319, Y.v385814] at p
  refine ⟨(e a).imp fun z e => (congrArg w729349 e).trans ((w210580 _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (w506176 ψ _).symm)),
    (w857025 _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 w456038) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end w915273

end w581521.w569026.w449706
