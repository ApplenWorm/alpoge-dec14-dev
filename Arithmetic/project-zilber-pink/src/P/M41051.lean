import P.M60406
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w265969
open Matrix w581521.L w581521.w380013.w719333 Polynomial
open w581521.w476069.w473444 (w410350 w422105)
open IsNilpotent (exp)
variable {n ρ : ℕ} {L : w148367 n} {R : Type} [CommRing R]
section
variable {V A : Type} [AddCommGroup V] [Module R V] [Ring A] [Algebra R A] {Φ : A →ₗ[R] Module.End R V}
variable (Φ) in
structure w119405 : Prop where
  one : Φ 1 = 1
  mul : ∀ {a b}, Commute a b → Φ (a * b) = Φ a * Φ b
theorem w119405.pow (h : w119405 Φ) (a) (k : ℕ) : Φ (a ^ k) = Φ a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, pow_succ, h.mul ((Commute.refl a).pow_left k), ih]
theorem w119405.v509967 (h : w119405 Φ) {a} (n : IsNilpotent a) : IsNilpotent (Φ a) := n.imp fun k e => by rw [← h.pow, e, map_zero]
variable [Module ℚ A] [Module ℚ (Module.End R V)]
theorem w119405.ex (h : w119405 Φ) {a} (n : IsNilpotent a) : Φ (exp a) = exp (Φ a) := by
  obtain ⟨k, e⟩ := n
  rw [IsNilpotent.exp_eq_sum e, IsNilpotent.exp_eq_sum (k := k) (by rw [← h.pow, e, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h.pow]
theorem w331645 {a b : Module.End R V} (c : Commute a b) (w173738 : IsNilpotent a) (nb : IsNilpotent b) {β : V}
    (h : exp a β = exp b β) : a β = b β := by
  have w570428 := c.isNilpotent_sub w173738 nb
  rw [← add_sub_cancel b a, IsNilpotent.exp_add_of_commute (c.symm.sub_right rfl) nb w570428, Module.End.mul_apply] at h
  replace h := ((Module.End.isUnit_iff _).1 nb.isUnit_exp).1 h
  obtain ⟨d, e, k⟩ := w422105 w570428
  rw [e, mul_assoc, (k _ rfl).eq, ← mul_assoc, add_assoc, ← one_add_mul, LinearMap.add_apply, Module.End.one_apply, add_eq_left] at h
  exact sub_eq_zero.1 (((Module.End.isUnit_iff _).1 ((k _ rfl).isNilpotent_mul_right w570428).isUnit_one_add).1
    (h.trans (map_zero _).symm) : (a - b) β = 0)
end
abbrev w103826 (n : ℕ) (R : Type) [CommRing R] := w295602 n R →ₗ[R] w427199 n R
def w250711 : w427199 n R →ₗ[R] Module.End R (w103826 n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulLeft R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def w566685 : w427199 n R →ₗ[R] Module.End R (w103826 n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulRight R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def w717005 : w427199 n R →ₗ[R] Module.End R (w103826 n R) := LinearMap.mk₂ R (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem w807026 (A : w427199 n R) (β x) : w250711 A β x = A * β x := rfl
theorem w312133 (A : w427199 n R) (β x) : w566685 A β x = β x * A := rfl
theorem w064361 (A : w427199 n R) (β x) : w717005 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem w292313 {a b : Module.End R (w103826 n R)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem w289135 : w119405 (w250711 (n := n) (R := R)) := ⟨w292313 fun _ _ => by rw [w807026, one_mul]; rfl, fun _ => w292313 fun _ _ => by
  simp only [Module.End.mul_apply, w807026, mul_assoc]⟩
theorem w915629 : w119405 (w566685 (n := n) (R := R)) := ⟨w292313 fun _ _ => by rw [w312133, mul_one]; rfl, fun c => w292313 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, w312133, mul_assoc]⟩
theorem w372653 : w119405 (w717005 (n := n) (R := R)) := ⟨w292313 fun _ _ => by rw [w064361, one_mulVec]; rfl, fun c => w292313 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, w064361, mulVec_mulVec]⟩
theorem w817061 (a b : w427199 n R) : Commute (w250711 a) (w717005 b) :=
  show w250711 a * w717005 b = w717005 b * w250711 a from w292313 fun _ _ => by simp only [Module.End.mul_apply, w807026, w064361]
theorem w732677 (a b : w427199 n R) : Commute (w250711 a) (w566685 b) :=
  show w250711 a * w566685 b = w566685 b * w250711 a from w292313 fun _ _ => by simp only [Module.End.mul_apply, w807026, w312133, mul_assoc]
theorem w562945 (a b : w427199 n R) : Commute (w717005 a) (w566685 b) :=
  show w717005 a * w566685 b = w566685 b * w717005 a from w292313 fun _ _ => by simp only [Module.End.mul_apply, w312133, w064361]
section
variable (u : IsUnit (w825663 L R).det)
include u
theorem rep (φ : w295602 n R →ₗ[R] R) : ∃ y, ∀ x, x ⬝ᵥ w825663 L R *ᵥ y = φ x := ⟨(w825663 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem v668078 {δ : w427199 n R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) : ∃ y, δ = ad L R y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ w447472 L R)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (w307637 fun a b => ?_)⟩
  have : _ = (ad L R (ad L R b *ᵥ a) * δ).trace := e (ad L R b *ᵥ a)
  rw [w891079, w343292] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, w891079, w891079, d, w343292]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm
end
def w879198 (ρ : ℕ) (M : w427199 n R) : Prop :=
  ∀ (P : Matrix (Fin (ρ + 1)) (Fin n) R) (Q : Matrix (Fin n) (Fin (ρ + 1)) R), (P * M * Q).det = 0
theorem w879198.mul {M : w427199 n R} (h : w879198 ρ M) (U V : w427199 n R) : w879198 ρ (U * M * V) := fun P Q => by
  simpa only [Matrix.mul_assoc] using h (P * U) (V * Q)
theorem w499619 (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R) : w879198 ρ (B * C) := fun P Q => by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc]
  generalize P * B = A, C * Q = A'
  rw [show A * A' = (of fun i => (Fin.cons 0 (A i) : Fin (ρ + 1) → R)) * of (Fin.cons 0 A' : Fin (ρ + 1) → Fin (ρ + 1) → R) by
    ext i k; simp [mul_apply, Fin.sum_univ_succ]; rfl, det_mul, det_eq_zero_of_column_eq_zero 0 fun _ => rfl, zero_mul]
variable (L ρ) in
def w799124 (h : w295602 n R) : Prop := ∃ (S : w427199 n R) (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R), ad L R h = B * C ∧
  ∀ i, ad L R ((1 - ad L R h * S)ᵀ i) * (1 - ad L R h * S) = 0 ∧ ad L R ((1 - ad L R h * S)ᵀ i) *ᵥ h = 0
variable {h : w295602 n R} {g g' : w427199 n R}
theorem w799124.map (r : w799124 ρ L h) {R' : Type} [CommRing R'] (φ : R →+* R') : w799124 ρ L (φ ∘ h) := by
  obtain ⟨S, B, C, e, c⟩ := r
  refine ⟨φ.mapMatrix S, B.map φ, C.map φ, by rw [← w600122, e, RingHom.mapMatrix_apply, Matrix.map_mul], fun i => ?_⟩
  rw [← w600122 φ h, ← map_mul, ← map_one φ.mapMatrix, ← map_sub,
    show (φ.mapMatrix (1 - ad L R h * S))ᵀ i = φ ∘ (1 - ad L R h * S)ᵀ i from rfl, ← w600122, ← map_mul, w719333.v337269, (c i).1, (c i).2]
  exact ⟨map_zero _, funext fun _ => map_zero φ⟩
theorem v757872 {ε : R} (e : ε * ε = 0) {M N : w427199 (ρ + 1) R} (a : ∀ i, M i 0 = 0) (b : ∀ i j, M i (Fin.succ j) = (1 : w427199 _ R) i j.succ)
    (c : ∀ i, N i 0 = (1 : w427199 _ R) i 0) (z : (M + ε • N).det = 0) : ε = 0 := by
  rw [show M + ε • N = (1 + ε • N) * diagonal (Fin.cons ε fun _ => 1) from Matrix.ext fun i j => by
    rw [mul_diagonal, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine j.cases ?_ fun j => by rw [b, Fin.cons_succ, mul_one]
    rw [a, c, Fin.cons_zero]
    linear_combination -(1 : w427199 _ R) i 0 * e, det_mul, ((isUnit_iff_isUnit_det _).1 (IsNilpotent.isUnit_one_add
      ⟨2, by rw [_root_.smul_pow, sq ε, e, zero_smul]⟩)).mul_right_eq_zero] at z
  simpa [Fin.prod_univ_succ] using z
variable (L) in
def v536410 (g : w427199 n R) : Prop := ∃ Y : w427199 n R[X], w954675 L (1 + (X : R[X]) • Y) ∧ (evalRingHom 1).mapMatrix (1 + (X : R[X]) • Y) = g
theorem v536410.mul : v536410 L g → v536410 L g' → v536410 L (g * g') := fun ⟨Y, a, b⟩ ⟨Y', a', b'⟩ => ⟨Y + (1 + (X : R[X]) • Y) * Y', by
  rw [smul_add, ← add_assoc, ← mul_smul_comm, ← mul_one_add, map_mul, b, b']
  exact ⟨a.mul a', rfl⟩⟩
variable [Algebra ℚ R]
theorem w970231 {y : w295602 n R} (z : IsNilpotent (ad L R y)) : v536410 L (exp (ad L R y)) := by
  have z' : IsNilpotent (ad L R[X] ((X : R[X]) • C ∘ y)) := by rw [w758509, ← w600122]; exact (z.map _).smul _
  obtain ⟨c, e, -⟩ := w422105 z'
  refine ⟨ad L R[X] (C ∘ y) * (1 + ad L R[X] ((X : R[X]) • C ∘ y) * c), ?_⟩
  rw [← smul_mul_assoc, ← w758509, mul_one_add, ← add_assoc, ← mul_assoc, ← e, z'.map_exp, w600122]
  exact ⟨w354342 z', congrArg (fun v => exp (ad L R v)) (funext fun i => by simp)⟩
theorem v054060 (M : w427199 n R[X]) (k : ∀ (R' : Type) [CommRing R'] [Algebra ℚ R'] (π : R[X] →+* R'), IsNilpotent (π X) →
    w879198 ρ (π.mapMatrix M)) : w879198 ρ ((evalRingHom 1).mapMatrix M) := fun P Q => by
  have z : (P.map C * M * Q.map C).det = 0 := Polynomial.ext fun N => X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      exact k _ _ ⟨N + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩ _ _)))
    N N.lt_succ_self
  have := congrArg (evalRingHom 1) z
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, map_zero,
    show evalRingHom (1 : R) ∘ C = id from funext fun _ => eval_C, Matrix.map_id, Matrix.map_id] at this
theorem w987335 (r : w799124 ρ L h) (x : w295602 n R) : w879198 ρ (ad L R x) := by
  have := v054060 (ρ := ρ) (ad L R[X] (C ∘ h + (X : R[X]) • C ∘ (x - h))) fun R' _ _ π ⟨j, z⟩ => by
    obtain ⟨S, B, B', e, c⟩ := r.map (π.comp C)
    choose m hm using fun i => lift (c i).1 (c i).2 j 0 (by rwa [zero_add]) 0 (π.comp C ∘ (x - h)) (mulVec_zero _)
    rw [w600122, show π ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h) from
      funext fun i => by simp]
    generalize ad L R' (π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h)) = A at hm
    have k : A * (1 - ad L R' (π.comp C ∘ h) * S + π X • (of m)ᵀ) = 0 := Matrix.ext fun a i => congrFun (hm i) a
    obtain ⟨V, hV⟩ := (IsNilpotent.isUnit_one_add (r := π X • (of m)ᵀ) ⟨j, by rw [_root_.smul_pow, z, zero_smul]⟩).exists_right_inv
    rw [sub_add_eq_add_sub, mul_sub, sub_eq_zero, e] at k
    have := (w499619 B B').mul A (S * V)
    rwa [← mul_assoc, mul_assoc A, ← k, mul_assoc, hV, mul_one] at this
  rwa [w600122, show evalRingHom 1 ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = x from funext fun i => by simp] at this
variable (u : (w825663 L ℚ).det ≠ 0) (r : w799124 ρ L h)
include u r
theorem w676838 (a : w954675 L (1 + g)) (z : IsNilpotent g) : w879198 ρ g := by
  obtain ⟨k, z⟩ := z
  obtain ⟨N, n1, w570428, -⟩ := w410350 k g (by rw [pow_succ, z, zero_mul])
  have q := w331645 ((w817061 N N).add_right (w732677 N N)) (w289135.v509967 n1) ((w562945 N N).isNilpotent_add (w372653.v509967 n1) (w915629.v509967 n1))
    (β := w447472 L R) (by
      rw [IsNilpotent.exp_add_of_commute (w562945 N N) (w372653.v509967 n1) (w915629.v509967 n1), ← w289135.ex n1, ← w372653.ex n1, ← w915629.ex n1, w570428]
      exact LinearMap.ext fun x => by rw [Module.End.mul_apply, w807026, w064361, w312133]; exact a x)
  obtain ⟨y, rfl⟩ := v668078 (L := L) (δ := N) (by
    rw [show w825663 L R = (algebraMap ℚ R).mapMatrix (w825663 L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm,
      ← RingHom.map_det]
    exact u.isUnit.map _) fun x => eq_sub_of_add_eq (by
      have := (LinearMap.congr_fun q x).symm
      rwa [LinearMap.add_apply, LinearMap.add_apply, w807026, w064361, w312133] at this)
  obtain ⟨c, e, -⟩ := w422105 n1
  rw [w570428, add_assoc, add_right_inj, mul_assoc, ← mul_one_add] at e
  rw [e, ← one_mul (ad L R y * _), ← mul_assoc]
  exact (w987335 r y).mul _ _
theorem w326404 (p : v536410 L g) : w879198 ρ (g - 1) := by
  obtain ⟨Y, a, rfl⟩ := p
  rw [map_add, map_one, add_sub_cancel_left]
  refine v054060 _ fun R' _ _ π ⟨j, z⟩ => w676838 u (r.map (π.comp C)) (by simpa only [map_add, map_one] using w883293 π a) ⟨j, ?_⟩
  rw [show π.mapMatrix ((X : R[X]) • Y) = π X • π.mapMatrix Y from Matrix.ext fun _ _ => map_mul π _ _, _root_.smul_pow, z, zero_smul]
omit u r
variable {F : Type} [Field F]
theorem w595079 {M : w427199 n F} (s : (minpoly F M).Separable) : ∃ S, M * (1 - M * S) = 0 := by
  obtain ⟨q, ⟨a, b, e⟩, z⟩ : ∃ q : F[X], IsCoprime X q ∧ aeval M (X * q) = 0 := by
    by_cases d : X ∣ minpoly F M
    · obtain ⟨q, e⟩ := d
      exact ⟨q, (e ▸ s).isCoprime, e ▸ minpoly.aeval F M⟩
    · exact ⟨_, irreducible_X.coprime_iff_not_dvd.2 d, by rw [map_mul, minpoly.aeval, mul_zero]⟩
  have := congrArg (aeval M) (show X * (1 - X * a) = b * (X * q) by linear_combination -X * e)
  rw [map_mul _ b, z, mul_zero, map_mul, map_sub, map_one, map_mul, aeval_X] at this
  exact ⟨_, this⟩
theorem v236714 (M : w427199 n F) : ∃ (B : Matrix (Fin n) (Fin M.rank) F) (C : Matrix (Fin M.rank) (Fin n) F), M = B * C := by
  let β := (Module.finBasis F (LinearMap.range M.mulVecLin)).equivFun
  refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ β.symm.toLinearMap),
    LinearMap.toMatrix' (β.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict), ?_⟩
  refine (LinearMap.toMatrix'_toLin' M).symm.trans (.trans (congrArg _ (LinearMap.ext fun x => ?_)) (LinearMap.toMatrix'_comp _ _))
  exact (congrArg Subtype.val (β.symm_apply_apply (M.mulVecLin.rangeRestrict x))).symm
open LinearMap Module in
theorem v761929 {M H A : w427199 n F} (a : H * A = 0) (i : ∀ v, M ^ n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) {c : w295602 n F} (c0 : c ≠ 0)
    (k : M *ᵥ c = 0) : ∃ (P : Matrix (Fin (H.rank + 1)) (Fin n) F) (q : Fin H.rank → w295602 n F), P *ᵥ c = Pi.single 0 1 ∧
      ∀ j, P *ᵥ M *ᵥ q j = Pi.single j.succ 1 := by
  have w374330 : ∀ j v, M ^ (n + j) *ᵥ v = 0 → M ^ n *ᵥ v = 0 := fun j v z => by
    have := End.ker_pow_eq_ker_pow_finrank_of_le (f := toLin' M) (m := n + j) (by simp)
    rw [finrank_fin_fun, ← toLin'_pow, ← toLin'_pow] at this
    exact this.le z
  have d1 := finrank_le_finrank_of_injective (f := (A.mulVecLin.domRestrict (ker (M ^ (n + 1)).mulVecLin)).codRestrict
    (ker H.mulVecLin) fun v => (mulVec_mulVec v.1 H A).trans (by rw [a, zero_mulVec])) ((injective_iff_map_eq_zero _).2
      fun v z => Subtype.ext (i v (w374330 1 v v.2) (congrArg Subtype.val z)))
  have d2 := finrank_range_add_finrank_ker H.mulVecLin
  have d3 := finrank_range_add_finrank_ker (M ^ (n + 1)).mulVecLin
  obtain ⟨p, hp⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := range (M ^ (n + 1)).mulVecLin) (n := H.rank)
    (by rw [Matrix.rank]; omega)
  choose w hw using fun j => (p j).2
  have li := (hp.map' _ (Submodule.ker_subtype _)).finCons (x := c) fun m => by
    obtain ⟨v, e⟩ := Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (p j).2) m
    rw [mulVecLin_apply] at e
    exact c0 (by rw [← e, pow_succ', ← mulVec_mulVec, w374330 2 v (by rw [pow_succ', ← mulVec_mulVec, e, k]), mulVec_zero])
  obtain ⟨l, hl⟩ := (Fintype.linearCombination F _).exists_leftInverse_of_injective
    (ker_eq_bot.2 li.fintypeLinearCombination_injective)
  have t := fun j => LinearMap.congr_fun hl (Pi.single j 1)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, id_apply] at t
  exact ⟨toMatrix' l, fun j => M ^ n *ᵥ w j, (toMatrix'_mulVec _ _).trans (t 0), fun j => (toMatrix'_mulVec _ _).trans
    (.trans (congrArg l (by rw [mulVec_mulVec, ← pow_succ']; exact hw j)) (t j.succ))⟩

theorem w826746 : w889314 := fun D F _ _ g A h i s w085426 hA inj a b ga gb => by_contra fun c0 => by
  obtain ⟨R, _, _, ψ, ε, e0, e⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (_ : AlgebraicClosure F →+* R) (ε : R),
      ε ≠ 0 ∧ ε * ε = 0 := ⟨DualNumber (AlgebraicClosure F), _, inferInstance, algebraMap _ _, DualNumber.eps,
    fun z => one_ne_zero (congrArg TrivSqZeroExt.snd z), DualNumber.eps_mul_eps⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp (algebraMap F _) := ⟨_, rfl⟩
  have p : ∀ x ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad D.L (AlgebraicClosure F) x) ∧ u = exp (ad D.L (AlgebraicClosure F) x)},
      w954675 D.L x ∧ v536410 D.L (ψ.mapMatrix x) := fun x m => by
    induction m using Submonoid.closure_induction with
    | mem _ m =>
      obtain ⟨y, z, rfl⟩ := m
      exact ⟨w354342 z, by rw [z.map_exp, w600122]; exact w970231 (w600122 ψ y ▸ z.map _)⟩
    | one => exact ⟨fun _ => by simp, 0, fun _ => by simp, by simp⟩
    | mul _ _ _ _ p q => exact ⟨p.1.mul q.1, by rw [map_mul]; exact p.2.mul q.2⟩
  obtain ⟨p1, p2⟩ := p _ i
  have gc : g *ᵥ ad D.L F a *ᵥ b = ad D.L F a *ᵥ b := (algebraMap F (AlgebraicClosure F)).injective.comp_left (by
    have := p1.w059037 (algebraMap F _ ∘ a) (algebraMap F _ ∘ b)
    simpa only [← RingHom.mapMatrix_apply, ← w600122, w719333.v337269, ga, gb] using this)
  obtain ⟨S, hS⟩ := w595079 s
  obtain ⟨B, B', f⟩ := v236714 (ad D.L F h)
  have w484959 : ∀ j, ad D.L F h *ᵥ (1 - ad D.L F h * S)ᵀ j = 0 := fun j => funext fun x => congrFun (congrFun hS x) j
  have r : w799124 _ D.L h := ⟨S, B, B', f, fun j => ⟨Matrix.ext fun x k => congrFun (w085426 _ _ (w484959 j) (w484959 k)) x,
    by rw [w605519, w484959, neg_zero]⟩⟩
  obtain ⟨P, q, q0, w087246⟩ := v761929 hA inj c0 (by rw [sub_mulVec, gc, one_mulVec, sub_self])
  have z : ad D.L R (ε • φ ∘ a) ^ 2 = 0 := by rw [w758509, _root_.smul_pow, sq ε, e, zero_smul]
  obtain ⟨c, x, -⟩ := w422105 ⟨2, z⟩
  have k := w326404 (w084195 D.mem) (r.map φ) (p2.mul (w970231 ⟨2, z⟩)) (P.map φ) ((of (Fin.cons b q))ᵀ.map φ)
  rw [x, ← sq, z, zero_mul, add_zero, show ψ.mapMatrix (g.map _) = φ.mapMatrix g from hφ ▸ rfl, mul_one_add, add_sub_right_comm,
    w758509, mul_smul_comm, ← w600122, ← map_mul, ← map_one φ.mapMatrix, ← map_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at k
  have t : ∀ (M : w427199 D.n F) x j, (P * M * (of (Fin.cons b q))ᵀ).map φ x j = φ ((P *ᵥ M *ᵥ (Fin.cons b q : _ → w295602 D.n F) j) x) :=
    fun M x j => by rw [mulVec_mulVec]; rfl
  refine e0 (v757872 e (fun x => ?_) (fun x j => ?_) (fun x => ?_) k)
  · rw [t, Fin.cons_zero, sub_mulVec, gb, one_mulVec, sub_self, mulVec_zero, Pi.zero_apply, map_zero]
  · rw [t, Fin.cons_succ, w087246, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]
  · rw [t, Fin.cons_zero, ← mulVec_mulVec b, gc, q0, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]

end w581521.w380013.w265969
