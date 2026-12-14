import P.M48376
import P.M67319
import P.M76490
import P.M50669

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset NormedSpace w581521.L
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w748115 w213904)
open w926680 (w277309 w300119 w704127 w651324 w871141 w373212 w697109 w055914)
open w926680.A w569026 w569026.w708367
open w569026.v747052 hiding M
variable {D H H' H₁ : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a f : w427199 m ℚ} {z G : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : w295602 D.n ℝ} {c' : w295602 H.n ℝ} {l : w427199 D.n ℚ}
theorem v481252 {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : w295602 j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem w360878 {n : ℕ} {W : Submodule ℝ (w295602 n ℝ)} (h : ∀ x, w729349 x ∈ W) (v : w295602 n ℝ) : v ∈ W := w934931.2 (fun x _ => h x) w889875
theorem w884586 {n : ℕ} {v : w295602 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def w600159 : w295602 D.n ℚ →ₗ[ℚ] w427199 m ℚ := Fintype.linearCombination ℚ ρ
theorem w926562 (x : w295602 D.n ℚ) : up ℝ (w600159 ρ x) = w258383 ρ (w729349 x) := w894227 x
theorem w565251 (f : ℝ →ₗ[ℚ] ℚ) (v : w295602 D.n ℝ) : (w258383 ρ v).map f = w600159 ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [w258383, w600159, Fintype.linearCombination_apply, Matrix.sum_apply, w093127, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def w413139 : Set (w427199 m ℚ) := insert a (Set.range fun i => w600159 ρ (φ *ᵥ Pi.single i 1))
theorem w744206 {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : w295602 H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (w600159 ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [w600159, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem w415854 {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (w427199 m Z)} (h : ∀ x, up Z (w600159 ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : w295602 H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := w744206 x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure w725258 (H D : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : w295602 D.n ℝ) : Prop where
  s : v699051 H
  inj : Function.Injective (w343542 φ).mulVec
  hom : ∀ x v, ad D.L ℝ (w343542 φ *ᵥ x) *ᵥ w343542 φ *ᵥ v = w343542 φ *ᵥ ad H.L ℝ x *ᵥ v
  w684624 : ∀ v, ad D.L ℝ c *ᵥ w343542 φ *ᵥ v = 0
  w481399 : (∀ ω ∈ w137743 D, ∃ ω' ∈ w137743 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ w137743 H, ∃ ω ∈ w137743 D, ω * φ = φ * ω'
theorem w779527 (s : w651324 D l H φ c) : w725258 H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (w343542 φ).mulVecLin).2 fun v k => w884586 fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((w717446 f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => w360878 (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (w343542 φ *ᵥ v) ∘ₗ w447472 D.L ℝ ∘ₗ (w343542 φ).mulVecLin)
    ((w343542 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ w447472 H.L ℝ)) (fun x => v481252 (show ad D.L ℝ (w343542 φ *ᵥ w729349 x) * w343542 φ = w343542 φ * ad H.L ℝ (w729349 x) by
      rw [w506176, w691207, w691207, ← w932100, ← (s.hom.2.2 x).1, w932100]) v) x,
  w360878 (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (w343542 φ).mulVecLin)) fun x => (congrArg _ (w506176 φ x)).trans (s.hom.2.2 x).2, s.w481399⟩
theorem w132305 (s : v699051 D) : w725258 D D 1 0 := ⟨s, fun _ _ => by simp [w261683], by simp [w261683], by simp [w611040],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem w725258.comp (u : w725258 H D φ c) (v : w725258 H' H φ' c') : w725258 H' D (φ * φ') (w343542 φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [w932100, mulVec_mulVec] using k)),
    fun _ _ => by simp only [w932100, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [w932100, ← mulVec_mulVec, w512220, add_mulVec, u.hom, u.w684624, v.w684624, mulVec_zero, add_zero],
    fun ω k => (u.w481399.1 ω k).elim fun ω' k => (v.w481399.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.w481399.2 ω k).elim fun ω' k => (u.w481399.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem w725258.exp (u : w725258 H D φ c) (x : w295602 H.n ℝ) : exp (ad D.L ℝ (w343542 φ *ᵥ x)) * w343542 φ = w343542 φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (w343542 φ *ᵥ x) ^ i * w343542 φ = w343542 φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (w343542 φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (w343542 φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((w343542 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (v481252 (k i) v))
theorem w495279 (s : v699051 H) {W : Set (w295602 H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : w295602 H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => w884586 fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (w729349 x) v p, f, by rw [w691207, w717446]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem w667805 (s : w651324 D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ w240050.w620167.v424036 H, w343542 (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((w343542 (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (w240050.w620167.w287158 _ y (w343542 (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - w343542 l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : w343542 l *ᵥ (w343542 φ *ᵥ _ + c) = w343542 φ *ᵥ _ + c := (s.w373349.subset ⟨_, (w239370 (w535715 (r • x))).2 y p, rfl⟩).2
        rw [w758509, mulVec_add] at this
        simp only [mulVecLin_apply, show w343542 (l * φ - φ) = w343542 l * w343542 φ - w343542 φ from w932100 l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (w495279 s.hom.1 (W := {v ∈ w240050.w620167.v424036 H | w343542 (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨w240050.w620167.v714870 x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (w717446 f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (w128633 H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (w240050.w620167.w347119 (D := H))
  rw [w605519, h _ ⟨w240050.w620167.v714870 x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem w989982 {v : w295602 D.n ℝ} {S : Set (w427199 m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (w258383 ρ v)) {W : Submodule ℝ (w295602 D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (w600159 ρ x)) → w729349 x ∈ W) : v ∈ W :=
  (w934931 (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (w600159 ρ))).2 k (w990276.2 fun f s p => w565251 f v ▸
    (w432297 f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (w432297 f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem w436895 : w579530 ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem w787245 : v201174 ψ a = -a := (w436895 p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem w182403 (v : w295602 D.n ℝ) : v201174 ψ (w258383 ρ v) = -w258383 ρ v := (w436895 p).iff.2 ((w751745 p v).trans (mul_neg _ _).symm)
theorem w407230 (v : w295602 D.n ℚ) : v201174 ψ (w600159 ρ v) = -w600159 ρ v := w853170 (K := ℝ) (by rw [← w187716, map_neg, w926562, w182403 p])
theorem w059037 (x y : w295602 D.n ℝ) : w258383 ρ (ad D.L ℝ x *ᵥ y) = w258383 ρ x * w258383 ρ y - w258383 ρ y * w258383 ρ x := w159196 p x y
theorem w603763 {y : w295602 D.n ℝ} (k : v010796 ρ ψ z y) : v071449 ψ (w269734 ρ z y) := fun x u => w986322 k (by
  have : v201174 ψ (w269734 ρ z y) = -w269734 ρ z y := by
    rw [w269734, map_add, map_smul, w698773, w182403 p, (w436895 p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((w436895 p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((w436895 p).w067924 this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem v150566 : ∃ ω ∈ w137743 D, (∀ v, w258383 ρ (w343542 ω *ᵥ v) = up ℝ a * up ℝ a * w258383 ρ v) ∧ w137743 D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := w258383 ρ ∘ₗ (w343542 ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ w258383 ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (w894227 fun j => ω j i).symm.trans (congrArg w093127 (k.2.1 i))
      simp only [w364151, map_mul] at this
      simpa [← w698773, w126567, ← mul_assoc] using! this), k.2.2⟩
variable (u : w725258 H D φ c)
include u
theorem w171169 {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : w748115 H₁ H ι N X) {W : Submodule ℝ (w427199 m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, w258383 ρ (w343542 φ *ᵥ w343542 ι *ᵥ w729349 x) ∈ W) (v : w295602 H.n ℝ) : w258383 ρ (w343542 φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, w802905, w538570⟩ := v150566 p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, w258383 ρ v ∈ W → w258383 ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (w802905 v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine w360878 (W := W.comap (w258383 ρ ∘ₗ (w343542 φ).mulVecLin)) (fun x => show w258383 ρ (w343542 φ *ᵥ w729349 x) ∈ W from w506176 φ x ▸ w926562 (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ w600159 ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.w481399.2 ω r
  show up ℝ (w600159 ρ (φ *ᵥ _)) ∈ W
  rw [← v481252 w, w926562, ← w506176, ← w506176, ← w506176]
  exact s _ (w538570 r') _ (h y)
theorem w370625 : ∀ y ∈ LinearMap.range (w258383 ρ ∘ₗ (w343542 φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (w258383 ρ ∘ₗ (w343542 φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, w802905, -⟩ := v150566 p
  obtain ⟨ω', -, w⟩ := u.w481399.1 ω o
  exact ⟨w343542 ω' *ᵥ v, (congrArg _ (v481252 (by rw [← w932100, ← w, w932100]) v)).trans (w802905 _)⟩
theorem w745423 (v : w295602 H.n ℝ) : Commute (w258383 ρ c) (w258383 ρ (w343542 φ *ᵥ v)) := sub_eq_zero.1 ((w059037 p _ _).symm.trans (by rw [u.w684624, map_zero]))
theorem w731500 (k : ∀ v, Commute (up ℝ f) (w258383 ρ (w343542 φ *ᵥ v))) {x : w295602 H.n ℚ} (h : w258383 ρ (w343542 φ *ᵥ w729349 x) * up ℝ f ≠ 0) :
    ∀ v, w258383 ρ (w343542 φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (w495279 u.s (W := {v | w258383 ρ (w343542 φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, w059037 p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ w600159 ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show w600159 ρ (φ *ᵥ _) * f = 0 by
      rw [← w717446, ← w565251, ← (w432297 g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [w506176, ← w926562, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem v379560 : ∀ β ∈ w997872 H, ∃ h ∈ w997872 D, ∃ A, Lift ρ ψ a h A ∧ h * w343542 φ = w343542 φ * β ∧
    ∀ y, (∀ v, Commute y (w258383 ρ (w343542 φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : w427199 H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ w997872 H, P β from
    k _ ⟨1, w428869, 1, v653947, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, w080042⟩ => ⟨_, w745806 (w535715 _) r, _, v438869 (w029953 p (w343542 φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (w080042 y s)⟩
  exact fun P o k => w346857 isPreconnected_connectedComponentIn subset_rfl w428869 Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, w846479, mul_eq_one_comm.1 (L.w755093 (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem w078375 {y : w295602 H.n ℝ} (hy : w343542 φ *ᵥ y + c ∈ D.X) (k : v010796 ρ ψ z (w343542 φ *ᵥ y + c)) :
    w982008 (Algebra.adjoin ℚ (w413139 ρ a φ)).toSubmodule := w528103 k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (w161975 p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(w093127 ψ * w)) (w175835 p (Commute.refl _) (w220290 p _).symm).eq
  refine ⟨-w258383 ρ (w343542 φ *ᵥ w178655 H.L y *ᵥ w729349 (Pi.single i 1)), neg_mem (w415854 (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' w413139 ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := w309961 p hy (w343542 φ *ᵥ w729349 (Pi.single i 1))
  simp only [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w512220, u.hom, u.w684624, add_zero] at this
  simp only [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, w926562, ← w506176]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (w751745 p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(w093127 ψ * w)) this)
omit u
variable (inj : Function.Injective (w258383 ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (w614456 : (w825663 D.L ℤ).det ∣ q)
include inj q0 dq w614456
theorem w103532 {x : w295602 D.n ℝ} (h : w258383 ρ x ∈ Λ m) : ∃ y : w295602 D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, w729349 y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← w926562, ← w565251, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (w427199 D.n ℝ) := {
    carrier := {T | ∀ v, w258383 ρ v ∈ Λ m → w258383 ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, w258383 ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← w698773, w126567]; exact dq k
  have w119547 : ∀ v, w258383 ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => w059037 p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (w258383 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (w772506 q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => w608183.w123324.w216860 (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) w853170).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (w119547 _ (b k)) (w119547 _ h)
      rwa [show q • Pi.single k 1 = w729349 (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [w729349, r], w691207, w691207,
        ← w932100] at this)))
  obtain ⟨s, hs⟩ := w614456
  refine ⟨s • (w825663 D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = w825663 D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← w891079, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (w825663 D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show w825663 D.L ℚ = (w825663 D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have w694113 : (((w825663 D.L ℤ).adjugate *ᵥ w) i : ℚ) = (w825663 D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have w033666 : (q : ℚ) = (w825663 D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((w825663 D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [w694113, sq]; linear_combination -(q * x i) * w033666).trans (by simp [w729349])
theorem w927848 (w398810 : ∀ x ∈ Λ m, q • v201174 ψ x ∈ Λ m) {N : ℕ} (w314287 : 0 < N) {v : w427199 m ℝ} (w573381 : v ∈ Λ m) (w659517 : G = 1 + (q ^ 4 * N) • v)
    (g1 : v201174 ψ G * G = 1) (h : ∀ x, G * w258383 ρ x * v201174 ψ G ∈ LinearMap.range (w258383 ρ)) :
    ∃ γ : w473129 D.n, w217210 N γ.1 1 ∧ w954675 D.L (w656176 ℝ γ) ∧ ∀ x, G * w258383 ρ x * v201174 ψ G = w258383 ρ (w656176 ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : v201174 ψ G = 1 + (q ^ 3 * N) • q • v201174 ψ v := by rw [w659517, map_add, (w436895 p).v122109, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => w103532 p inj q0 dq w614456 (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem w573381 (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (w398810 v w573381) _) : v201174 ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (w398810 v w573381)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← w698773, w126567, congrArg (· * w093127 (ρ k) * v201174 ψ G) w659517, add_mul, add_mul, one_mul,
      congrArg (w093127 (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show w093127 (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : w427199 D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * w258383 ρ x * v201174 ψ G = w258383 ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, v201174 ψ G) ∘ₗ w258383 ρ) (g := w258383 ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : w954675 D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, w059037 p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (v201174 ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.w825663 hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (w084195 D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end w581521.w011635
