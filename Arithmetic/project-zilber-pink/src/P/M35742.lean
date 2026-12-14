import P.M18870
import P.M26240

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix MvPolynomial NumberField w581521.w933418 Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem w154402 {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem w566179 (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem w079515 (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := w154402 (.id F) (fun _ m => w566179 (l m)) i
def w661122 (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem w151181 (m : h ∈ S) : S ≤ w661122 S h m := fun a u => ⟨0, by simpa using u⟩
theorem w116771 (m : h ∈ S) : h⁻¹ ∈ w661122 S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem w141192 (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : w661122 S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem w633555 (m : h ∈ S) (n : h ≠ 0) (e : S' = w661122 S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, w116771 m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem w907203 (m : h ∈ S) (n : h ≠ 0) (e : S' = w661122 S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := w633555 m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem w032528 (m : h ∈ S) (n : h ≠ 0) (e : S' = w661122 S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := w633555 m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem w964490 (m : h ∈ S) (i : IsIntegral (w661122 S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (w151181 m)).toAlgebra
  haveI := w633555 m n rfl (w151181 m)
  haveI : IsScalarTower S (w661122 S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem w645784 {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem w567926 {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra w340002 F] {O O' : Subring ℂ}
theorem w411931 : a ∈ w220534 F O ↔ ∃ c : w340002, c.1 ∈ O ∧ algebraMap w340002 F c = a := Iff.rfl
theorem w320738 {c : w340002} (m : c.1 ∈ O) : algebraMap w340002 F c ∈ w220534 F O := ⟨c, m, rfl⟩
theorem w658033 (l : O ≤ O') : w220534 F O ≤ w220534 F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem w647731 (l : ∀ c : w340002, c.1 ∈ O → algebraMap w340002 F c ∈ S) : w220534 F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def v728589 (σ : ℂ ≃+* ℂ) (c : w340002) : w340002 := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem w218894 : w143928 3 := ⟨three_pos, dvd_rfl⟩

namespace w128585
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : w427199 D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : w473129 D.n}
instance : CharZero W.F := (algebraMap w340002 W.F).charZero_iff (algebraMap w340002 W.F).injective |>.1 inferInstance
theorem w820043.v509008 (h : W.w820043 y a z) : a ∈ W.L y := h.2.1
theorem w464624 (m : y ∈ D.X) (a : W.L y) : W.w820043 y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem w820043.v584265 (h : W.w820043 y a z) (h' : W.w820043 y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem w820043.add (h : W.w820043 y a z) (h' : W.w820043 y b z') : W.w820043 y (a + b) (z + z') :=
  ⟨h.1, add_mem h.v509008 h'.v509008, (map_add _ (⟨a, h.v509008⟩ : W.L y) ⟨b, h'.v509008⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem w820043.mul (h : W.w820043 y a z) (h' : W.w820043 y b z') : W.w820043 y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.v509008 h'.v509008, (map_mul _ (⟨a, h.v509008⟩ : W.L y) ⟨b, h'.v509008⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem w820043.v480196 (h : W.w820043 y a z) : W.w820043 y (-a) (-z) := ⟨h.1, neg_mem h.v509008, (map_neg _ (⟨a, h.v509008⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem w820043.v121055 (h : W.w820043 y a z) (h' : W.w820043 y b z') : W.w820043 y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.v480196
theorem w328476 (m : y ∈ D.X) : W.w820043 y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem w558381 (m : y ∈ D.X) : W.w820043 y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem w850069 (m : y ∈ D.X) (n : ℕ) : W.w820043 y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem w820043.pow (h : W.w820043 y a z) (n : ℕ) : W.w820043 y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using w328476 h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem w799733 {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.w820043 y (a i) (z i)) :
    W.w820043 y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w558381 m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem w820043.v164908 (h : W.w820043 y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (w464624 h.1 ⟨_, i⟩)).v584265 (mul_inv_cancel₀ n ▸ w328476 h.1)
  simp [e] at this
theorem w820043.int (h : W.w820043 y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.w820043 y s z) (i : a ∈ W.w473227 S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.v509008
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.v509008⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem w300491.v509008 (h : W.w300491 y ε) : y ∈ D.X := (h 1).1
theorem w300491.le (h : W.w300491 y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).v509008
theorem w809121 (m : y ∈ D.X) (l : S ≤ W.L y) : W.w300491 y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem w300491.v584265 (h : W.w300491 y ε) (h' : W.w300491 y ε') : ε = ε' := RingHom.ext fun a => (h a).v584265 (h' a)
theorem w300491.v163401 (h : W.w300491 y ε) (l : S' ≤ S) : W.w300491 y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem w300491.v479243 {ε : ↥(S ⊔ S') →+* ℂ} (h : W.w300491 y (ε.comp (inclusion le_sup_left))) (h' : W.w300491 y (ε.comp (inclusion le_sup_right))) :
    W.w300491 y ε := by
  have k := w809121 h.v509008 (sup_le h.le h'.le)
  rwa [w645784 ((k.v163401 _).v584265 h) ((k.v163401 _).v584265 h')] at k
theorem w828602 {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.w820043 y a (ε a)) : W.w300491 y ε := by
  have k := w809121 m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).v509008))
  rwa [w567926 e fun a u => (k a).v584265 (h a u)] at k
theorem w051149 {p : ℕ} (v : v921748 p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.w820043 y s z) : ∃ ε : S →+* v.V, W.w300491 y (w427383 v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.v509008
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, w809121 u.1 le⟩
def w503246 (W : w128585 D C s K) (y : w295602 D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem w529505 (m : y ∈ D.X) : a ∈ W.w503246 y O ↔ ∃ z ∈ O, W.w820043 y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ w464624 m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.v509008⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem w993411 : a ∈ W.w473227 S ↔ IsIntegral S a := Iff.rfl
theorem w708049 : S ≤ W.w473227 S := fun _ => w566179
theorem w277693 (l : S ≤ W.w473227 S') : W.w473227 S ≤ W.w473227 S' := fun _ => w154402 (.id _) l
theorem w768119 (l : S ≤ S') : W.w473227 S ≤ W.w473227 S' := w277693 (l.trans w708049)
theorem w549229 (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.w473227 S') (i : a ∈ W.w473227 S) : e a ∈ W.w473227 S' := w154402 e l i
theorem w137668 (m : b ∈ W.w473227 S') (l : S ≤ w661122 _ b m) : W.w473227 S ≤ w661122 _ b m := fun _ i =>
  let ⟨n, u⟩ := w964490 m (w079515 l i); ⟨n, w277693 le_rfl u⟩
theorem w002804 : a ∈ W.v080436 M ↔ ∀ γ ∈ D.w499190 M, W.π (w277309 γ.1) a = a := by simp [v080436, mem_iInf]
theorem w086218 (l : M ∣ M') : W.v080436 M ≤ W.v080436 M' := fun _ u => w002804.2 fun γ m => w002804.1 u γ (w912113 l m)
theorem w804615 (h : a ∈ W.v080436 M) : a⁻¹ ∈ W.v080436 M := w002804.2 fun γ m => by rw [map_inv₀, w002804.1 h γ m]
theorem w768671 : w220534 W.F O ≤ W.v080436 M := w647731 fun c _ => w002804.2 fun _ _ => AlgEquiv.commutes _ c
theorem w706542 (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := w220534 W.F O) (subset_closure ⟨l, rfl⟩)
theorem w319990 (h : w220534 W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem w321681 {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (w658033 l) _
theorem w186820 (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem w683317 (h : a ∈ W.w473227 (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.w473227 (W.Z O i') := by
  refine w137668 (w708049 (w706542 i)) (w319990 ((le_sup_left.trans w708049).trans (w151181 _)) fun l => ⟨1, w708049 ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (w186820 n _).symm ▸ w706542 l
theorem w261893 : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem v132512 {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
include A
namespace w706838
theorem w688498 (m : y ∈ D.X) (c : w340002) : W.w820043 y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem v308409 (h : W.w820043 y a z) (n : z ≠ 0) : W.w820043 y a⁻¹ z⁻¹ := by
  have k := w464624 h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.v509008⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.v584265 (e ▸ w558381 h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.v584265 (w328476 h.1)) ▸ k
theorem v964276 (h : W.w820043 y a z) (h' : W.w820043 y b z') (n : z' ≠ 0) : W.w820043 y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.v308409 h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.w820043 y e w ∧ (w = 0 → e = 0)) → W.w820043 y a z → W.w820043 y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.v584265 (u.v121055 u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.w820043 y a z → W.w820043 y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).v584265 u'
theorem w540514 (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [w221738] using (A.pull 1 1 w150567 y u.1 a z).1 u
theorem w604077 (h : w940399 D D d α) (h' : w940399 D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (w138600 h' h) y u.1 a z).2 (w354353 β α y ▸ (A.pull _ _ h' _ (w711136 h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem v914241 (h : w940399 D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.w604077 h (w991288 h), w840396 h, A.w540514]
theorem w263328 (h : w940399 D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.w604077 (w991288 h) h, w518282 h, A.w540514]
theorem w355939 (m : γ ∈ D.w499190 M) (k : y ∈ D.X) : W.w820043 y (W.π (w277309 γ.1) a) z ↔ W.w820043 (w581521.v089970 γ y) a z :=
  w149260 γ y ▸ A.pull 1 _ (w316940 m) y k a z
theorem w444696 (m : γ ∈ D.w499190 M) (u : a ∈ W.v080436 M) (h : W.w820043 y a z) : W.w820043 (w581521.v089970 γ y) a z :=
  (A.w355939 m h.1).1 ((w002804.1 u γ m).symm ▸ h)
theorem w470172 (h : w940399 D D d α) (u : a ∈ W.v080436 M) : W.π α a ∈ W.v080436 (M * d ^ 2) := w002804.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := w167493 h m
  rw [A.w604077 (w316940 m) h, e, ← A.w604077 h (w316940 k), w002804.1 u δ k]
theorem w423858 (m : γ ∈ D.w499190 3) : W.ζ (w277309 γ.1) = W.ζ 1 := by simpa using (A.w692588 1 1 1 1 w150567 w150567).2 γ m
theorem w254677 (h : w940399 D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.w692588 d α 1 1 h w150567).1 i l
theorem w268876 (h : w940399 D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.v080436 (3 * d ^ 2) := w002804.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := w167493 h m
  rw [(A.w692588 _ _ _ _ (w316940 m) h).1, e, (A.w692588 _ _ _ _ h h).2 δ k, A.w423858 (w912113 (dvd_mul_right _ _) m)]
theorem w250593 (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.v080436 M := w086218 h (A.w268876 w150567 i l)
theorem w723442 (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (w319990 w768671 (A.w250593 h i)) w708049
theorem w927159 (a : 𝓞 K) : ∃ c : w340002, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem w289787 (m : y ∈ D.X) (a : 𝓞 K) : W.w820043 y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.w927159 a; e ▸ u ▸ A.w688498 m c
theorem w751288 (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ w220534 W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.w927159 a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem w635633 (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.w927159 a; u ▸ AlgEquiv.commutes _ c
theorem w842204 : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem w011437 (a : 𝓞 K) : W.κ a ∈ W.S j := (A.w842204.1 le_rfl).1.1 a
theorem w618466 (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.w842204.1 le_rfl).1.2 l
theorem w612190 (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := v132512 A.w011437 A.w618466 _
theorem w780204 (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := v132512 (fun a => le_sup_left (a := w220534 _ _) (A.w751288 V a)) w706542 _
theorem w112907 : W.Z O (W.i j) ≤ W.S j ⊔ w220534 W.F O := w319990 le_sup_right fun l => le_sup_left (a := W.S j) (A.w618466 l)
theorem w936046 (h : w940399 D D d α) : W.h i j α ∈ W.v080436 (3 * d ^ 2) := v132512 (fun a => w768671 (A.w751288 ⊤ a)) (A.w268876 h i) _
theorem w936024 (h : 3 ∣ M) : W.S j ≤ W.v080436 M := A.w842204.2 ⟨⟨fun a => w768671 (A.w751288 ⊤ a), A.w250593 h _⟩, w804615 (natCast_mem (W.v080436 M) N),
  w804615 (w086218 (M := 3 * 1 ^ 2) h (A.w936046 w150567))⟩
theorem w543339 (m : γ ∈ D.w499190 3) (u : a ∈ W.S j) : W.π (w277309 γ.1) a = a := w002804.1 (A.w936024 dvd_rfl u) γ m
theorem w984460 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem w096560 (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.w984460 j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem w443571 (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem w409804 (h : w940399 D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.w254677 h i i
  simp [f, e, n] at this
theorem w037540 (h : w940399 D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.w443571 j'
  have n := A.w409804 h (A.w096560 j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.w635633]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.w254677 h _ l)).trans (by field_simp)).symm)
theorem w455429 (h : w940399 D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.w037540 h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.w409804 h (A.w096560 j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem w262106 (h : w940399 D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.w037540 h i j'
  obtain ⟨_, -, q⟩ := A.w984460 j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.w409804 h (A.w096560 j')
  have w570428 := A.w455429 (j' := j') h n
  have w074350 : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [w128585.h, q]
  refine map_le_iff_le_comap.2 (A.w842204.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.w635633 a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.w254677 h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (v132512 k w P)) u)
    have w809400 := right_ne_zero_of_mul (q' ▸ w570428)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem w675509 : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.w540514 b).symm ▸ u, fun u => ⟨_, u, A.w540514 _⟩⟩
theorem w855678 (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = w661122 S _ (l (A.w612190 j')) := by
  refine le_antisymm (sup_le (w151181 _) (A.w675509.ge.trans (A.w262106 w150567 (A.w096560 j) (fun a => w151181 _ (l (A.w011437 a)))
    (w151181 _ (l (A.w842204.1 le_rfl).2.1)) (fun a => w151181 _ (l (A.w618466 a))) (w116771 _)))) (w141192 _ (A.w455429 w150567 (A.w096560 j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.w037540 w150567 (W.i j) j'
  rw [he, A.w540514, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.w618466 _) _) (A.w842204.1 le_rfl).2.2)
theorem w092841 (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ w220534 W.F V.toSubring = w661122 _ _ (A.w780204 (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.w842204.2 ⟨⟨fun a => w151181 _ (le_sup_left (a := w220534 _ _) (A.w751288 V a)), fun l => w151181 _ (w706542 l)⟩,
    w151181 _ (le_sup_left (a := w220534 _ _) ⟨(N : w340002)⁻¹, ?_, by simp⟩), w116771 _⟩) (le_sup_left.trans (w151181 _)))
    (w141192 _ (A.gen j).2.1 A.w112907 (le_sup_left (a := W.S j) (A.w842204.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem w889826 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 w150567 i (W.i j)).2 y m).2 n).2.v164908 (div_ne_zero (A.w096560 j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.w618466 i)
theorem w674406 (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.w820043 y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 w150567 i l).2 y m).2 n).2
theorem w359164 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.w473227 (W.S j ⊔ w220534 W.F ⊤) ≤ W.L y :=
  (w137668 (w708049 (A.w780204 ⊤)) ((A.w092841 ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, w708049 u⟩)).trans
    (w141192 _ (A.gen j).2.1 ((A.reg y m _).1 (A.w889826 m l)).2 (l (A.w842204.1 le_rfl).2.2))
theorem v157470 {p : ℕ} {v : v921748 p} {ε : W.S j →+* v.V} (h : W.w300491 y (w427383 v ε)) : w151962 v C (W.i j) y := by
  have n := A.w889826 h.v509008 h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.w618466 l⟩ := fun l => (A.w674406 h.v509008 n l).v584265 (h ⟨_, A.w618466 l⟩)
  obtain ⟨T, m, q⟩ := A.w984460 j
  refine ⟨h.v509008, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, v132512 A.w011437 A.w618466 P⟩ * ⟨_, (A.w842204.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [w128585.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end w706838
end w128585

end w581521.w167885
