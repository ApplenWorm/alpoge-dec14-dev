import P.M39599
import P.M10000
import P.M86749
import P.M62028

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w248003.w971503
open Matrix w581521.L w581521.LT w581521.LT.A.K w581521.w209888.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open w209888 (w579530 w831843 w214344 v657442 v785893)
open w926680 (w871141)
variable {n : ℕ} {L : w148367 n} {A B M N X e ω : w427199 n ℂ} {S W : w579530 n ℂ} {a b u v w x : w295602 n ℂ} {μ : ℂ}

theorem w179504 (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem w111640 (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := w468006 N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem w690420 (c : Commute A B) (v : w295602 n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem w959523 (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := w309092.1 m
  obtain ⟨w, p, q⟩ := w448031 (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [w690420 c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem v122109 (c : Commute A B) (h : ∀ z : ℂ, w214344 (A + z • B) ≤ w214344 A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨w309092.2 ⟨v, k.1, k.2.1⟩, w309092.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => w309092.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := w959523 c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := w732004 A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, w179504 fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := w959523 (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem w455305 (w766565 : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : w427199 n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c w766565)) h
  have w823203 := z ((Commute.refl _).sub_right (c' (cN.add_left w766565))) h'
  have w874698 := z ((c (cN.add_left w766565)).symm.sub_right d) h'
  have w673434 := z ((c' w766565).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c w766565).eq, (c' w766565).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 w823203 w874698 w673434
  linear_combination (w823203 - t1 + w673434 - w874698) / 2
theorem w920222 (d : v593690 A) (d' : v593690 B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := w732004 A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [w690420 (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem v532100 (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem w955998 (a : w295602 n ℂ →ₗ[ℂ] w427199 n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : w427199 n ℂ →L[ℂ] w295602 n ℂ →L[ℂ] w295602 n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : w427199 n ℂ →L[ℂ] w427199 n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : w295602 n ℂ →L[ℂ] w295602 n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def w915899 : w579530 n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem w459168 : x ∈ w915899 L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [w915899, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem w664542 (s : w496833 L S) (m : x ∈ w915899 L S) (h : ∀ y ∈ w915899 L S, v027078 L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, w915672⟩ := s.inv
  exact w915672 x (h _ (w459168.2 fun a k => w915672 _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (w459168.1 m _ (c2 a k)), v027078, mulVec_zero, dotProduct_zero])))
theorem w309379 (d : v593690 (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → v027078 L x y = 0) : ∀ y ∈ W, v027078 L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.w883369
  have := h _ (sub_mem m (w006465 p N _ (N y m))) (q y).1
  rwa [v027078, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← w519622, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def w071842 : Prop := e * e = e ∧ (∀ a b, v027078 L (e *ᵥ a) b = v027078 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem w071842.v509008 (p : w071842 L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem w071842.le (p : w071842 L e S) (x : w295602 n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem w071842.w067924 (p : w071842 L e W) (s : w496833 L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.v509008.1 (N _ (p.le x)), p.2.1, p.2.1, v027078, v027078, w519622, w519622]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.v509008.1 (N _ (p.le y)))))
theorem w103851 (x : w295602 n ℚ) : ad L ℂ (w512442 n x) = w871141 (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, w871141, Matrix.sum_apply]
theorem v054334 (φ : ℂ →ₗ[ℚ] ℚ) {x : w295602 n ℚ} (h : ad L ℂ (w512442 n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [w103851] at h
  exact funext fun i => by simpa [w871141, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem w751309 (s : w496833 L S) (d : v593690 (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ w915899 L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ w915899 L S := by
  obtain ⟨e, w855738 : w071842 L e S⟩ := proj (M := S) fun w => s.w258507
  obtain ⟨g, w605533 : w071842 L g (S ⊔ w915899 L S)⟩ := proj (L := L) (M := S ⊔ w915899 L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.w258507 p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [v027078, add_dotProduct, show c ⬝ᵥ _ = 0 from s.w443008 c (w459168.1 q) z o, add_zero] at this
    exact w664542 s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => w605533.w067924 s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, w459168.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, w780697⟩ := v989340 s.sub (fun w => s.w258507) N
  replace w780697 : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← w550753, (w780697 y k).2]
  have w991243 := (w780697 u u1).trans (w567354 u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (w605533.v509008.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (w780697 y p).trans ?_⟩ q
    rw [← h u u1 w991243, mulVec_add, w459168.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.w883369
  have ce := w855738.w067924 s N
  have o := w955998 (M := 1 - M * ad L ℂ a * e) (u := u) (w447472 L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [w605519, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← w780697 _ (w006465 p N _ (w855738.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, w605533.1, sub_self]
  obtain ⟨w, w579066, k⟩ := exists_mulVec_eq_zero_iff.2 (v532100 (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, w223984, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (w006465 p N _ (w855738.le v)), k⟩
      have w586492 : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← w690420 (cg y w223984).exp_left, mulVec_sub, mulVec_mulVec, w605533.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (w755093 (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← w758509, ← w512220, ← w855738.v509008.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← w690420 (w855738.w067924 s (s.sub y w223984)).exp_left, add_mulVec, w586492, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, w586492, sub_zero, one_mulVec,
        ← w954675.w059037 (w206903 y), mulVec_sub, w690420 (cg _ (w855738.le _)), h _ (w855738.le _) (by
          rw [mulVec_add, w855738.v509008.1 u1, mulVec_add, w991243, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            w855738.v509008.1 (w006465 p N _ (N _ (w855738.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← w512220, add_sub_cancel] at k
  have w586492 := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, w605533.1, mulVec_zero] at w586492
  rw [mul_assoc, gg, mul_zero, add_zero] at w586492
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, w586492, zero_add, sub_zero, one_mulVec] at k
  exact w579066 ((w605533.v509008.1 (r w k)).symm.trans w586492)

variable {D : w063846} {V : w508236 D.n}
theorem w370057 : v015092 (D.w481399 V) = w915899 D.L (v015092 V) := by
  refine le_antisymm (fun x m => w459168.2 fun a k => (w121806 (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (w512442 D.n)))
    (w190160 (W' := ⊥) (fun a k b m => w860166.1 m a k) a k x m)) fun x m => w101330.2 fun φ => w860166.2 fun a k =>
      v054334 φ (w459168.1 m _ (w451526 k))
theorem w461812 {a : w295602 D.n ℂ} {X : w427199 D.n ℂ} (m : X ∈ v784864 D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (w121806 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (w871141 ω) ∘ₗ w447472 D.L ℂ)
        (LinearMap.mulRight ℂ (w871141 ω) ∘ₗ w447472 D.L ℂ))).2 (fun x _ => ?_) (w101330.2 fun _ => trivial), fun _ _ => rfl⟩
      change w871141 ω * ad D.L ℂ _ = ad D.L ℂ _ * w871141 ω
      rw [w103851]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg w871141 (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← w690420 (q.1 a), k, mulVec_zero])]⟩
theorem w141985 (w485162 : F.w814132) : w387882 := by
  intro D U y a w109547 ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := w082310 w109547.1 ((w485162 D _ y).2 w109547).2.1.ge
  replace d := w210344 d
  rw [w370057]
  refine ⟨fun b h t p => ?_, fun b h => w751309 s d (w344644.1 N) (w451526 m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := w461812 (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [w605519, ← w690420 (c v), w605519 v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.v253188 fun v => w309379 (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← w690420 (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((w519622 t b v).trans (congrArg _ ?_))) v trivial
    rw [v027078, e b h, e v q, w891079, w891079, o, o, ← mul_assoc, (c b).eq]
  · rw [← w370057]
    refine (w121806 (W := v657442 D U ⊔ D.w481399 (v657442 D U))).2 (fun v o => ?_) (w101330.2 fun φ => r _ (v054334 φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (w512442 D.n) v c).symm ▸ Submodule.add_mem_sup (w451526 p) (w451526 q)
theorem w011104 (w485162 : F.w814132) (w525304 : w813492) : w463601 := by
  refine fun D U y a w109547 N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := w082310 w109547.1 ((w485162 D _ y).2 w109547).2.1.ge
  have d := w210344 sep
  replace N := w344644.1 N
  generalize v015092 (v657442 D U) = S at *
  obtain ⟨-, E, e1, e2, w694113, -⟩ := w525304 D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (w244791 k))
  have o := fun ε p b (m : b ∈ S) k => v122109 (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← w758509, ← w512220]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, w823203⟩ := w635027 D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => w820623 (by
    rw [w550753, sub_mulVec, q, w063307 D.mem t1 q, sub_self])
  obtain ⟨u, u1, w780697⟩ := v989340 (z := b - t) s.sub (fun w => s.w258507) fun w q => by
    rw [w550753, sub_mulVec]; exact sub_mem (s.sub b m w q) (w006465 t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (w664542 s (w459168.2 fun w q => w820623 (w780697 w q).2) fun v q => by
    rw [v027078, w198395, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((w999931 (z v (w459168.1 q b m)) w823203).trans (s.w443008 v (w459168.1 q) u u1).symm))
  have k' := z a (w820623 k)
  obtain rfl := sub_eq_zero.1 (s.w258507 u1 (w309379 d N k' fun v p q => by
    rw [v027078, w891079, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (w455305 (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left w823203) (o ε r v p q) (by
        rw [← mul_add, ← w512220]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ v784864 D (ad D.L ℂ a) := (Submodule.span_le (p := (v784864 D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (w694113.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := w804949 p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← w690420 (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := w920222 (M := (ε * ad D.L ℂ b - M) * ε) d t2 (w244791 k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact w111640 (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end w581521.w248003.w971503
