import P.M32854

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E.w344946 w581521.Top.U Module w581521.w234091
open w581521.E.w590302 hiding w600122 w101144
open scoped w581521.E.w590302
open E (w870640 v419327 w625294 v734540 w265173)
open W (w748115 w039537)
variable {n m r : ℕ} {L : w148367 n} {D₀ D : w063846} {ι : w271790 D₀ D} {K : Type} [Field K]
variable (L K) in
def v642264 : Subalgebra K (w427199 n K) := Subalgebra.centralizer K (v325187 L K)
theorem w160964 {g : w427199 n K} : g ∈ v642264 L K ↔ ∀ X ∈ v325187 L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem w235855 (x : w295602 n K) : ad L K x ∈ v642264 L K := w160964.2 fun _ c => (w327887.1 c x).symm
theorem w360859 {g g' : w427199 n K} (h : g ∈ v642264 L K) (i : g * g' = 1) : g' ∈ v642264 L K := w160964.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← w160964.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem w544383 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : w427199 n K} (h : g ∈ v642264 L K) : g.map f ∈ v642264 L K' :=
  w160964.2 fun _ => w949285 fun ω w => by rw [← w263182 f, ← Matrix.map_mul, ← Matrix.map_mul, w160964.1 h _ (w413334 w)]
theorem w661603 {g : w427199 n ℚ} (h : g ∈ v642264 L ℚ) : w246276 K g ∈ v642264 L K := w544383 (Rat.castHom K) h
theorem w255639 {l : ℕ} [Fact l.Prime] {g : w427199 D.n ℚ_[l]} : w900565 D g ↔ g ∈ v642264 D.L ℚ_[l] :=
  ⟨fun h => w160964.2 fun _ => w949285 fun ω w => h ω (w327887.1 w), fun h _ w => w160964.1 h _ (w413334 (w327887.2 w))⟩
theorem w723328 {g : w427199 D.n ℚ} : g ∈ v642264 D.L ℚ ↔ ∀ ω ∈ W.w137743 D, g * ω = ω * g := w160964.trans (forall_congr' fun _ => w327887.imp .rfl)
theorem w490907 {J} (p : J ∈ w715738 L) {v : w295602 n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ w825663 L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (w084195 p) (funext fun i => by simpa using h i)
variable (ι K) in
def w934057 : w892880 D₀.n D.n K := (w825663 D₀.L K)⁻¹ * (w246276 K ι)ᵀ * w825663 D.L K
theorem w259532 (a v) : a ⬝ᵥ w825663 D₀.L K *ᵥ w934057 ι K *ᵥ v = (w246276 K ι *ᵥ a) ⬝ᵥ w825663 D.L K *ᵥ v := by
  rw [w934057, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (w084195 D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem w715784 (h : Top.U.w949582 D₀.L D.L ι) {ω} (c : ω ∈ v325187 D.L K) : w934057 ι K * ω * w246276 K ι ∈ v325187 D₀.L K :=
  w327887.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (w490907 D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, w259532, (h.v508012 K).w059037, w845727 c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← w519622, w259532,
      (h.v508012 K).w059037, w519622, neg_neg, sub_self])
structure w060009 (ι : w271790 D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → w427199 D.n ℤ
  x : ∀ j, Fin (m j) → w295602 D₀.n ℤ
  J : w892880 D.n D₀.n ℤ
  j : w234091.w277309 J = ι
  o : ∀ j k, w234091.w277309 (O j k) ∈ v325187 D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  w168457 : Top.U.w949582 D₀.L D.L ι
theorem w907377 {z : w427199 D.n ℤ} (h : E.w137743 D ⊤ z) : w234091.w277309 z ∈ v325187 D.L ℚ := w327887.2 fun y => by
  have e : ∀ i, w234091.w277309 z * w447472 D.L ℚ (Pi.single i 1) = w447472 D.L ℚ (Pi.single i 1) * w234091.w277309 z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, w600122] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from w360149 i] at this
  rw [w945512, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem w099150 {X : ℕ} (b : w748115 D₀ D ι 1 X)
    (h : ∀ a, w684624 a ∈ Submodule.span ℤ {v | ∃ z x, E.w137743 D ⊤ z ∧ v = w692049.w277309 z *ᵥ ι *ᵥ w684624 x}) : Nonempty (w060009 ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : w234091.w277309 (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => w907377 (c j k), fun j => w143237 (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((w680328 _ _).trans (congrArg _ ((w680328 _ _).trans (congrArg (· *ᵥ _) hj))))
namespace w060009
variable (t : w060009 ι)
def ex (R : Type) [CommRing R] : w427199 D₀.n R →ₗ[R] w427199 D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem w477719 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : w427199 D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem w419407 {l : ℕ} [Fact l.Prime] (g : w427199 D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (w968726 (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (w110838 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((w962180 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((w968726 (norm_nonneg g)).1 le_rfl _ _))
theorem v345744 (g : w427199 D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, w246276 K (w234091.w277309 (t.O j k)) *ᵥ w246276 K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (w246276 K) t.j]
  have q : ∀ {a b : ℕ} (A : w892880 a b ℤ), w246276 K (w234091.w277309 A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem w908886 : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← w101144, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : w579530 D.n K} (h : ∀ ω ∈ v325187 D.L ℚ, ∀ a, w246276 K ω *ᵥ w246276 K ι *ᵥ a ∈ V) (v : w295602 D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.w908886, v345744]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : w892880 D.n r K} (h : ∀ ω ∈ v325187 D.L K, w934057 ι K * ω * A = w934057 ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (w490907 D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (w825663 D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (w246276 K ω *ᵥ w246276 K ι *ᵥ a) ⬝ᵥ w825663 D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [w650234 (w413334 w), ← w259532, mulVec_mulVec _ (w934057 ι K), mulVec_sub, mulVec_mulVec, h _ (w413334 w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem v584265 {A B : w427199 D.n K} (a : A ∈ v642264 D.L K) (b : B ∈ v642264 D.L K) (e : A * w246276 K ι = B * w246276 K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, w160964.1 a _ (w413334 w), w160964.1 b _ (w413334 w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : w427199 D₀.n K} (h : g ∈ v642264 D₀.L K)
include h
theorem v157470 {ω} (c : ω ∈ v325187 D.L K) : w934057 ι K * ω * t.ex K g = g * (w934057 ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.w908886]
  rw [← mulVec_mulVec, v345744, v345744, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := w160964.1 h _ (w715784 t.w168457 (mul_mem c (w413334 (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem w999026 : t.ex K g * w246276 K ι = w246276 K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.v157470 h c, Matrix.mul_assoc g, w160964.1 h _ (w715784 t.w168457 c), Matrix.mul_assoc]
theorem w733122 : t.ex K g ∈ v642264 D.L K := w160964.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.v157470 h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.v157470 h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem w623490 {A} (a : A ∈ v642264 D.L K) (e : A * w246276 K ι = w246276 K ι * g) : t.ex K g = A := t.v584265 (t.w733122 h) a ((t.w999026 h).trans e.symm)
theorem w354129 (h' : g' ∈ v642264 D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.w623490 (mul_mem h h') (mul_mem (t.w733122 h) (t.w733122 h')) (by
    rw [Matrix.mul_assoc, t.w999026 h', ← Matrix.mul_assoc, t.w999026 h, Matrix.mul_assoc])
omit h in
theorem w050534 (x : w295602 D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (w246276 K ι *ᵥ x) := t.w623490 (w235855 x) (w235855 _) (t.w168457.v508012 K x).symm
theorem w233688 (a : w954675 D₀.L g) : w954675 D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ w447472 D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ w447472 D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := w413334 (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), w160964.1 (t.w733122 h) _ c, ← mulVec_mulVec, w112261 c, w112261 c, ← mul_assoc, w160964.1 (t.w733122 h) _ c,
        mulVec_mulVec, t.w999026 h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.w050534, ← t.w050534, ← t.w354129 h (w235855 _),
        ← t.w354129 (w235855 _) h, a]
theorem w426225 (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.w354129 h (w360859 h i), i, w908886]
omit h
theorem w010327 {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (w246276 K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ v642264 D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (w235855 a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.w050534 a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, w908886]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.w354129 (l u) (l v)]; exact mul_mem p q
theorem w719358 {l : ℕ} [Fact l.Prime] {g : w427199 D₀.n ℚ_[l]} (h : g ∈ v642264 D₀.L ℚ_[l]) (a : w490593 D₀.L g) : w490593 D.L (t.ex _ g) :=
  w743056 (t.w233688 h a.1.2) (mul_eq_one_comm.1 (t.w426225 h (v449048 a.1).1)) ((w968726 one_pos.le).1 ((t.w419407 _).trans
    ((w968726 one_pos.le).2 a.2.1))) ((w968726 one_pos.le).1 ((t.w419407 _).trans ((w968726 one_pos.le).2 a.2.2)))
include t in
theorem w481399 {ω} (w : ω ∈ W.w137743 D₀) : ∃ ω' ∈ W.w137743 D, ι * ω = ω' * ι := by
  have h : ω ∈ v642264 D₀.L ℚ := w160964.2 fun X c => w155052 D₀.mem (w327887.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ w447472 D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ w447472 D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.w999026 h).symm⟩
  rw [w112261 (w413334 c), ← mul_assoc, w160964.1 (t.w733122 h) _ (w413334 c), mul_assoc, mul_assoc, ← t.w050534, ← t.w354129 h (w235855 _),
    ← t.w354129 (w235855 _) h, w]
end w060009
omit [CharZero K]
theorem w468310 {α α' : w427199 D.n ℚ} (a : w954675 D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : w039537 α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (w066167 (α := w343542 α) (fun _ => (w473014 (Rat.castHom ℝ) a).w715738
    ((w932100 α α').symm.trans ((congrArg w343542 i).trans w261683))) ((connectedComponentIn_eq h).le u))⟩
end w581521.E7
