import P.M90426
import P.M28043

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.A
open Matrix w581521.L w581521.E.w590302 Module
open w209888 (w579530 w732326)
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n}

abbrev up : w427199 n ℤ_[l] →+* w427199 n ℚ_[l] := (algebraMap ℤ_[l] ℚ_[l]).mapMatrix
abbrev w807418 : w427199 n ℤ_[l] →+* w427199 n (ZMod l) := (PadicInt.toZMod (p := l)).mapMatrix
theorem w143355 : Function.Injective (up (n := n) (l := l)) := Matrix.map_injective Subtype.val_injective
theorem w533717 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ 1) : ∃ B, up B = A := ⟨of fun i j => ⟨A i j, w777762.1 h i j⟩, rfl⟩
theorem w162911 {x : w295602 n ℚ_[l]} (h : ‖x‖ ≤ 1) : ∃ y : w295602 n ℤ_[l], (fun i => algebraMap ℤ_[l] ℚ_[l] (y i)) = x :=
  ⟨fun i => ⟨x i, (norm_le_pi_norm x i).trans h⟩, rfl⟩
theorem w486882 (y : w295602 n ℤ_[l]) : ‖fun i => algebraMap ℤ_[l] ℚ_[l] (y i)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (y i).2
theorem w776011 {z : ℤ_[l]} : PadicInt.toZMod z = 0 ↔ ‖algebraMap ℤ_[l] ℚ_[l] z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; rfl
theorem w549329 {A B : w427199 n ℤ_[l]} (h : ‖up A - up B‖ < 1) : w807418 A = w807418 B := by
  rw [← map_sub] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => w776011.2 ((w015743 one_pos).1 h i j)

omit [Fact l.Prime] in
theorem w644632 {K : Type} [Field K] {u : w427199 n K} (h : u * u = u) : (1 - u).trace = finrank K (LinearMap.ker (toLin' u)) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨fun x => show u *ᵥ (1 - u) *ᵥ x = 0 by rw [mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec],
    fun x m => show (1 - u) *ᵥ x = x by rw [sub_mulVec, one_mulVec, show u *ᵥ x = 0 from m, sub_zero]⟩
omit [Fact l.Prime] in
theorem w815087 {K : Type} [Field K] {Y : w427199 n K} {ρ : ℕ} (h : Y.charpoly.coeff ρ ≠ 0) : finrank K (LinearMap.ker (toLin' Y)) ≤ ρ :=
  (Submodule.finrank_mono (t := End.maxGenEigenspace (toLin' Y) 0) fun x m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using m⟩).trans
    ((LinearMap.finrank_maxGenEigenspace_zero_eq _).trans_le (Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [charpoly_toLin'])))
theorem w288699 (ln : n < l) {Y u : w427199 n ℤ_[l]} (id : u * u = u) {k ρ : ℕ} (a : w807418 Y ^ (k + 1) = w807418 u)
    (h : ∀ i ≤ ρ, (w807418 Y).charpoly.coeff i = 0) : ρ < finrank ℚ_[l] (LinearMap.ker (toLin' (up u))) := by
  have id' : w807418 u * w807418 u = w807418 u := by rw [← map_mul, id]
  have e1 := w644632 (u := up u) (by rw [← map_mul, id])
  have e2 := w644632 id'
  rw [← map_one up, ← map_sub, ← map_natCast (algebraMap ℤ_[l] ℚ_[l])] at e1
  rw [← map_one w807418, ← map_sub] at e2
  have w694113 := (AddMonoidHom.map_trace (PadicInt.toZMod (p := l)) (1 - u)).trans e2
  rw [Subtype.val_injective ((AddMonoidHom.map_trace (algebraMap ℤ_[l] ℚ_[l]) (1 - u)).trans e1), map_natCast,
    ZMod.natCast_eq_natCast_iff] at w694113
  rw [w694113.eq_of_lt_of_lt ((Submodule.finrank_le _).trans_lt (by simpa using ln)) ((Submodule.finrank_le _).trans_lt (by simpa using ln))]
  refine lt_of_lt_of_le ?_ (Submodule.finrank_mono (s := End.maxGenEigenspace (toLin' (w807418 Y)) 0) fun x m => ?_)
  · rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    exact Polynomial.le_natTrailingDegree (charpoly_monic _).ne_zero fun i m => h i (Nat.lt_succ_iff.1 m)
  · obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    rw [zero_smul, sub_zero] at hj
    rw [← IsIdempotentElem.pow_succ_eq j id', ← a, ← pow_mul, toLin'_pow]
    exact End.pow_map_zero_of_le (by nlinarith) hj

omit [Fact l.Prime] in
theorem w991374 {K : Type} [Field K] [CharZero K] {X H : w427199 n K} (h : X * H - H * X = X) : IsNilpotent X := by
  by_contra nn
  refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) (fun j => End.hasEigenvalue_of_hasEigenvector
    (x := X ^ j) ⟨End.mem_eigenspace_iff.2 ?_, fun z => nn ⟨j, z⟩⟩)
    (End.finite_hasEigenvalue (LinearMap.mulRight K H - LinearMap.mulLeft K H))
  show X ^ j * H - H * X ^ j = _
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, eq_add_of_sub_eq h, mul_add, ← mul_assoc, eq_add_of_sub_eq ih, Nat.cast_succ, add_smul,
      one_smul, add_mul, smul_mul_assoc, mul_assoc]; abel

omit [Fact l.Prime] in
theorem w823404 {k : Type} [Field k] (u : (w825663 L k).det ≠ 0) {P : w427199 n k} (id : P * P = P) (w537118 : Pᵀ * w825663 L k = w825663 L k * P) {y : w295602 n k}
    (m : P *ᵥ y = y) (c : ad L k y * P = P * ad L k y) (nil : IsNilpotent (ad L k y)) : ∃ h, (ad L k y * P) *ᵥ h = y := by
  by_contra f
  have kf : ∀ x y, (P *ᵥ x) ⬝ᵥ w825663 L k *ᵥ y = x ⬝ᵥ w825663 L k *ᵥ P *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w537118]
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L k y * P).mulVecLin) f inferInstance
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x ⬝ᵥ w825663 L k *ᵥ z = φ x := ⟨(w825663 L k)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  have e : ad L k y *ᵥ P *ᵥ z = 0 := w145796 u fun x => by
    rw [← neg_eq_zero, ← w519622, ← kf, mulVec_mulVec, ← c, hz]
    exact q.le ⟨_, ⟨x, rfl⟩, rfl⟩
  have e' := w343292 (L := L) y (P *ᵥ z)
  rw [e, w611040, eq_comm, sub_eq_zero] at e'
  refine p ?_
  rw [← hz, ← m, kf, w891079]
  exact (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right e' nil)).eq_zero

variable {π : w427199 n ℚ_[l]} {V : w579530 n ℚ_[l]}
theorem w150908 (u : (w825663 L ℚ_[l]).det ≠ 0) (h : w071842 L π V) {y : w295602 n ℚ_[l]} (m : ∀ x ∈ V, ad L ℚ_[l] y *ᵥ x ∈ V) :
    ad L ℚ_[l] y * π = π * ad L ℚ_[l] y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← w240368 h (m _ (w198786 h x)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact w145796 u fun w => by
    rw [← w391818 h, ← neg_eq_zero, ← w519622, ← w240368 h (m _ (w198786 h w)), w391818 h, mulVec_sub π, w240368 h (w198786 h x), sub_self,
      mulVec_zero, dotProduct_zero]

theorem w774116 (ln : n < l) (u1 : ‖(w825663 L ℚ_[l]).det‖ = 1) (h : w071842 L π V) {y : w295602 n ℚ_[l]} (m : y ∈ V) (n1 : ‖y‖ = 1) {k : ℕ}
    (t : ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1) : ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z)) := by
  have c := w150908 (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)) h (h.2.2.2.2 y m)
  obtain ⟨x, w382937, w733626, d⟩ : ∃ x ∈ V, ‖x‖ ≤ 1 ∧ ‖(ad L ℚ_[l] x - 1) *ᵥ y‖ < 1 := by
    have f := w240368 h m
    obtain ⟨P, rfl⟩ := w533717 ((w791763 zero_le_one).1 h.1)
    obtain ⟨y, rfl⟩ := w162911 n1.le
    rw [← w600122] at c t
    obtain ⟨x, hx⟩ := w823404 (L := L) (P := w807418 P) (y := fun i => PadicInt.toZMod (y i)) (by
        rw [← w367697 (PadicInt.toZMod (p := l)), ← RingHom.map_det, Ne, w776011, RingHom.map_det, w367697, u1]; exact lt_irrefl 1)
      (by rw [← map_mul, w143355 ((map_mul _ _ _).trans h.2.1)]) (by
        have w785456 : Pᵀ * w825663 L ℤ_[l] = w825663 L ℤ_[l] * P := w143355 (by rw [map_mul, map_mul, w367697]; exact h.2.2.1)
        have := congrArg w807418 w785456
        rw [map_mul, map_mul, w367697] at this
        exact this)
      (by rw [w101144, show P *ᵥ y = y from funext fun i => Subtype.val_injective (congrFun ((w101144 _ P y).symm.trans f) i)])
      (by rw [← w600122, ← map_mul, ← map_mul, w143355 ((map_mul _ _ _).trans (c.trans (map_mul _ _ _).symm))])
      ⟨k + 1, by rw [← w600122, ← map_pow, w549329 (B := 0) (by rwa [map_zero, sub_zero, map_pow]), map_zero]⟩
    choose x' hx' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (x i)
    rw [← funext hx', ← w600122, ← map_mul, w101144] at hx
    refine ⟨_, neg_mem (w198786 h _), (norm_neg _).trans_le ((w051035 ((w791763 zero_le_one).1 h.1) _).trans (w486882 x')), ?_⟩
    rw [sub_mulVec, one_mulVec, w846479, neg_mulVec, ← w605519, mulVec_mulVec, ← w600122, ← map_mul, w101144]
    exact (pi_norm_lt_iff one_pos).2 fun i => by
      rw [Pi.sub_apply, ← map_sub, ← w776011, map_sub, congrFun hx i, sub_self]
  have w119547 := (w317951 (L := L) x).trans w733626
  obtain ⟨Q, w824767, mQ, w430135, id, -, cl⟩ := w104601 (w312257 w119547 E.w590302.v551004)
  have w975141 : ad L ℚ_[l] x - 1 ∈ w006465 V := sub_mem (h.2.2.2.2 x w382937) (one_mem _)
  obtain ⟨z, hz⟩ : ∃ z, z = y - ((ad L ℚ_[l] x - 1) * Q) *ᵥ y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := fun e => by
    rw [hz, sub_eq_zero, w430135, ← mulVec_mulVec] at e
    exact (n1.symm.trans_le ((congrArg norm e).trans_le (w051035 w824767 _))).not_gt d
  have w684624 := (cl z).1 (by rw [hz, mulVec_sub, mulVec_mulVec, id, sub_self])
  rw [map_sub, toLin'_one, ← End.one_eq_id, ← one_smul ℚ_[l] (1 : End _ _)] at w684624
  exact ⟨x, w382937, z, hz ▸ sub_mem m (mul_mem w975141 (mQ (w006465 V).toSubmodule fun k => (w006465 V).pow_mem w975141 k) y m), fun e => (w684624.w648953 (c := -1) (by simp [e]) z0).ne
    (by simp), n, w438327 ln w733626 (w684624.map ((Commute.refl _).sub_left ((Commute.one_left _).smul_left _)) (w393805 w733626))⟩

theorem w364621 {d m : ℕ} {F : MvPolynomial (Fin d) ℤ_[l]} (hom : F.IsHomogeneous m) (m0 : m ≠ 0) (h : m < d) :
    ∃ c : Fin d → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ PadicInt.toZMod (MvPolynomial.eval c F) = 0 := by
  classical
  replace hom := hom.map (PadicInt.toZMod (p := l))
  have z0 : MvPolynomial.eval (0 : Fin d → ZMod l) (MvPolynomial.map (PadicInt.toZMod (p := l)) F) = 0 := by
    rw [MvPolynomial.eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simpa using m0.symm)
  have w269440 := char_dvd_card_solutions l (hom.totalDegree_le.trans_lt (h.trans_eq (Fintype.card_fin d).symm))
  obtain ⟨⟨c, hc⟩, c0⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : l.Prime).one_lt.trans_le (Nat.le_of_dvd
    (Fintype.card_pos_iff.2 ⟨⟨0, z0⟩⟩) w269440)) ⟨0, z0⟩
  choose c' hc' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c i)
  obtain rfl : (fun i => PadicInt.toZMod (c' i)) = c := funext hc'
  refine ⟨c', fun e => c0 (Subtype.ext e), Eq.trans ?_ hc⟩
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp _ _ _
theorem w887209 {h x y : w295602 n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : w056596 (toLin' (ad L ℚ_[l] h)) x) (b : w056596 (toLin' (ad L ℚ_[l] h)) y) :
    w056596 (toLin' (ad L ℚ_[l] h)) (ad L ℚ_[l] x *ᵥ y) := by simpa using w841010 n1 (c := 0) (by simp) a (by simpa using b)

set_option maxHeartbeats 1000000 in
theorem w512063 : w883683 := by
  rintro n L l _ ⟨J, w513829⟩ ln u1 π V h
  induction hd : finrank ℚ_[l] V using Nat.strong_induction_on generalizing π V with
  | _ d ih =>
  intro w173738
  by_contra no
  have u := w084195 (R := ℚ_[l]) w513829
  obtain ⟨V', hV'⟩ : ∃ V', V' = Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b} := ⟨_, rfl⟩
  have le : V' ≤ V := hV' ▸ Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact h.2.2.2.2 a p b q)
  have w059037 : ∀ a ∈ V, ∀ b ∈ V, ad L ℚ_[l] a *ᵥ b ∈ V' := fun a p b q => hV' ▸ Submodule.subset_span ⟨a, p, b, q, rfl⟩
  obtain ⟨P, rfl⟩ := w533717 ((w791763 zero_le_one).1 h.1)
  obtain ⟨j, hj⟩ : ∃ j : w295602 n ℤ_[l] →ₗ[ℤ_[l]] w295602 n ℚ_[l], ∀ x, j x = fun i => algebraMap ℤ_[l] ℚ_[l] (x i) :=
    ⟨(Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft _, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[l] (w295602 n ℤ_[l]), ∀ x, x ∈ N ↔ j x ∈ V' := ⟨(V'.restrictScalars _).comap j, fun _ => Iff.rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[ℤ_[l]] End ℤ_[l] (w295602 n ℤ_[l]), ∀ x, φ x = toLin' (ad L ℤ_[l] x.1 * P) :=
    ⟨(toLin' (R := ℤ_[l]) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ LinearMap.mulRight _ P ∘ₗ w447472 L ℤ_[l] ∘ₗ N.subtype, fun _ => rfl⟩
  let b := finBasis ℤ_[l] N
  have ev : ∀ c i, MvPolynomial.eval c ((φ.polyCharpoly b).coeff i) = (ad L ℤ_[l] (b.equivFun.symm c).1 * P).charpoly.coeff i :=
    fun c i => by
    have := φ.polyCharpoly_coeff_eval b (b.equivFun.symm c) i
    rwa [hφ, charpoly_toLin', ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  have gen : ∀ c₀, ∃ c, finrank ℚ_[l] (LinearMap.ker (toLin' (ad L ℚ_[l] (j (b.equivFun.symm (c₀ + (l : ℤ_[l]) ^ 3 • c)).1) * up P))) ≤
      φ.nilRank := fun c₀ => by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero b (MvPolynomial.funext_set (fun i => Set.range fun t => c₀ i + (l : ℤ_[l]) ^ 3 * t)
      (fun i => Set.infinite_range_of_injective fun s t e => mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2
        (Fact.out : l.Prime).ne_zero)) (add_left_cancel e)) fun x m => ?_)
    choose c hc using fun i => m i trivial
    obtain rfl : c₀ + (l : ℤ_[l]) ^ 3 • c = x := funext hc
    rw [map_zero, ev]
    refine by_contra fun k => (z c).not_ge (w815087 ?_)
    rw [hj, ← w600122, ← map_mul, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map]
    exact fun e => k (Subtype.val_injective e)
  have rk : finrank ℚ_[l] V' ≤ finrank ℤ_[l] N := (Submodule.finrank_mono (t := Submodule.span ℚ_[l] (Set.range fun i => j (b i).1))
    fun x m => by
      obtain ⟨k, hk⟩ := (v952861 (l := l) ‖x‖ one_pos).exists
      obtain ⟨y, hy⟩ := w162911 (x := (l : ℚ_[l]) ^ k • x) (by rw [norm_smul, norm_pow]; exact hk.le)
      rw [← hj] at hy
      have := congrArg (j ∘ₗ N.subtype) (b.sum_repr ⟨y, (hN y).2 (hy ▸ V'.smul_mem _ m)⟩)
      rw [map_sum] at this
      refine (Submodule.smul_mem_iff _ (pow_ne_zero k (w702372 (l := l)))).1 ((this.trans hy) ▸ sum_mem fun i _ => ?_)
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have dg : n - φ.nilRank < finrank ℤ_[l] N := by
    obtain ⟨c, hc⟩ := gen 0
    have w382937 := (hN _).1 (b.equivFun.symm (0 + (l : ℤ_[l]) ^ 3 • c)).2
    generalize j _ = x at hc w382937
    have e := (toLin' (ad L ℚ_[l] x * up P)).finrank_range_add_finrank_ker
    have lt := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.range (toLin' (ad L ℚ_[l] x * up P))) (t := V') (lt_of_le_not_ge
      (by rintro _ ⟨w, rfl⟩; rw [toLin'_apply, ← mulVec_mulVec]; exact w059037 x (le w382937) _ (w198786 h w)) fun ge => by
        obtain ⟨w, hw⟩ := ge w382937
        rw [toLin'_apply, ← mulVec_mulVec] at hw
        refine no ⟨x, le w382937, _, w198786 h w, fun z => ?_, hw.symm ▸ w991374 ((w343292 x _).symm.trans (congrArg _ hw))⟩
        obtain ⟨a, p, q⟩ := w173738
        refine q fun b' r => ?_
        obtain ⟨w', hw'⟩ := ge (w059037 a p b' r)
        rw [← hw, z, w611040, zero_mul, map_zero] at hw'
        exact hw'.symm)
    rw [finrank_fin_fun] at e
    have d0 : 0 < finrank ℤ_[l] N := (Nat.zero_le _).trans_lt (lt.trans_le rk)
    exact (Nat.sub_lt_iff_lt_add' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))).2
      (e.symm.trans_lt ((Nat.add_lt_add_of_lt_of_le (lt.trans_le rk) hc).trans_eq (add_comm _ _)))
  have hom := (φ.polyCharpoly_coeff_isHomogeneous b φ.nilRank (n - φ.nilRank) (by
    rw [finrank_fin_fun]; exact Nat.add_sub_cancel' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))))
  obtain ⟨c, c0, hc⟩ : ∃ c : _ → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ (φ.nilRank = n ∨
      PadicInt.toZMod (MvPolynomial.eval c ((φ.polyCharpoly b).coeff φ.nilRank)) = 0) := by
    by_cases z : n - φ.nilRank = 0
    · exact ⟨1, fun e => one_ne_zero ((map_one _).symm.trans (congrFun e ⟨0, z ▸ dg⟩)), .inl (le_antisymm
        (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _)) (Nat.sub_eq_zero_iff_le.1 z))⟩
    exact (w364621 hom z dg).imp fun _ k => ⟨k.1, .inr k.2⟩
  obtain ⟨c', hc'⟩ := gen c
  rw [ev] at hc
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] at hc'
  have lo := φ.nilRank_le_natTrailingDegree_charpoly (b.equivFun.symm c)
  rw [hφ, charpoly_toLin'] at lo
  obtain ⟨⟨w, w383109⟩, hw⟩ : ∃ w, w = b.equivFun.symm c' := ⟨_, rfl⟩
  obtain ⟨⟨Y, w117776⟩, hY⟩ : ∃ w, w = b.equivFun.symm c := ⟨_, rfl⟩
  rw [← hY] at hc hc' lo
  rw [← hw] at hc'
  have my := (hN Y).1 w117776
  have n1 : ‖j Y‖ = 1 := le_antisymm (hj Y ▸ w486882 Y) (not_lt.1 fun lt => c0 (by
    rw [hj] at lt
    have w682158 := (pi_norm_lt_iff one_pos).1 lt
    choose t ht using fun i => (PadicInt.norm_lt_one_iff_dvd (Y i)).1 (w682158 i)
    obtain rfl : Y = (l : ℤ_[l]) • t := funext ht
    rw [map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], V'.smul_mem_iff w702372] at my
    have := congrArg b.equivFun (show (l : ℤ_[l]) • (⟨t, (hN t).2 my⟩ : N) = _ from hY)
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact funext fun i => by simp [← this]))
  have w679729 : up (ad L ℤ_[l] Y) = ad L ℚ_[l] (j Y) := hj Y ▸ w600122 _ Y
  generalize j Y = y at *
  have ny := (w317951 (L := L) y).trans n1.le
  have w093081 := w150908 u h (h.2.2.2.2 y (le my))
  obtain ⟨Q, w824767, mQ, w430135, id, ⟨k, hk⟩, cl⟩ := w104601 ((w110838 ny _).trans ny)
  have c2 : Commute (ad L ℚ_[l] y * ad L ℚ_[l] y) (up P) := Commute.mul_left w093081 w093081
  have w593578 : Commute Q (up P) := (mQ (w768082 (up P) 0).toSubmodule fun k => ⟨c2.pow_left k, mul_zero _⟩).1
  have w419095 : (ad L ℚ_[l] y * ad L ℚ_[l] y)ᵀ * w825663 L ℚ_[l] = w825663 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) := by
    rw [transpose_mul, mul_assoc, w003932, mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, mul_assoc]
  have sQ : Qᵀ * w825663 L ℚ_[l] = w825663 L ℚ_[l] * Q := mQ (LinearMap.eqLocus (LinearMap.mulRight _ (w825663 L ℚ_[l]) ∘ₗ
    (transposeLinearEquiv _ _ _ _).toLinearMap) (LinearMap.mulLeft _ (w825663 L ℚ_[l]))) fun k =>
      show ((ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k)ᵀ * w825663 L ℚ_[l] = w825663 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k by
        rw [transpose_pow]
        exact (SemiconjBy.pow_right (a := w825663 L ℚ_[l]) (x := ad L ℚ_[l] y * ad L ℚ_[l] y) w419095.symm k).eq.symm
  have w995636 : ∀ x, (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) *ᵥ x = 0 ↔ w056596 (toLin' (ad L ℚ_[l] y)) x := fun x => (cl x).trans (by
    rw [toLin'_mul]
    exact ⟨fun a => w682731 (m := 2) (w393805 n1.le) (by rw [pow_two]; exact a), fun a => a.mul (Commute.refl _) (w393805 n1.le)⟩)
  have sU : (ad L ℚ_[l] y * ad L ℚ_[l] y * Q)ᵀ * w825663 L ℚ_[l] = w825663 L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) := by
    rw [transpose_mul, mul_assoc, w419095, ← mul_assoc, sQ, mul_assoc, ← w430135]
  have w441057 := c2.mul_left w593578
  obtain ⟨U, hU⟩ := w533717 ((w110838 ((w110838 ny _).trans ny) Q).trans w824767)
  have w456038 : ∀ x, ad L ℚ_[l] y *ᵥ x = 0 → up U *ᵥ x = 0 := fun x e => by
    rw [hU, w430135, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
  have w475049 : ∀ x, ad L ℚ_[l] y *ᵥ (ad L ℚ_[l] y * Q) *ᵥ x = up U *ᵥ x := fun x => by rw [hU, mulVec_mulVec, mul_assoc]
  have sz : ∀ x ∈ V, (ad L ℚ_[l] y * Q) *ᵥ x ∈ V := fun x m => by
    rw [← w240368 h m, mulVec_mulVec, (Commute.mul_left w093081 w593578).eq, ← mulVec_mulVec]; exact w198786 h _
  rw [← hU] at id hk w995636 sU w441057
  obtain ⟨E, hE⟩ : ∃ E : w579530 n ℚ_[l], ∀ x, x ∈ E ↔ x ∈ V ∧ up U *ᵥ x = 0 := ⟨V ⊓ LinearMap.ker (up U).mulVecLin, fun _ => Iff.rfl⟩
  have w597002 : ∀ x ∈ V, x - up U *ᵥ x ∈ E := fun x m => (hE _).2 ⟨sub_mem m (w475049 x ▸ h.2.2.2.2 y (le my) _ (sz x m)), by
    rw [mulVec_sub, mulVec_mulVec, id, sub_self]⟩
  by_cases all : V ≤ E
  · obtain ⟨k, hk⟩ := w341755 ln n1.le (hV' ▸ my) fun x m => (w995636 x).1 ((hE x).1 (all m)).2
    exact no (w774116 ln u1 h (le my) n1 hk)
  have w537404 : E ≤ V := fun x m => ((hE x).1 m).1
  by_cases w085426 : ∃ x ∈ E, ¬ E ≤ w595371 L x
  · have c1 : Commute (1 - up U) (up P) := (Commute.one_left _).sub_left w441057
    obtain ⟨x, p, z, q, r⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge w537404 all)) ((1 - up U) * up P) E
      ⟨(w791763 zero_le_one).2 ((w110838 (w312257 w581521.E.w590302.v551004 (w777762.2 fun i j => (U i j).2)) _).trans ((w791763 zero_le_one).1 h.1)),
        IsIdempotentElem.mul_of_commute c1 (IsIdempotentElem.one_sub id) h.2.1,
        by rw [transpose_mul, mul_assoc, transpose_sub, transpose_one, sub_mul, one_mul, sU, ← mul_one_sub, ← mul_assoc, h.2.2.1,
          mul_assoc, c1.eq], le_antisymm (by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec]; exact w597002 _ (w198786 h x)) fun x m => ⟨x, by
          rw [mulVecLin_apply, ← mulVec_mulVec, w240368 h (w537404 m), sub_mulVec, one_mulVec, ((hE x).1 m).2, sub_zero]⟩,
        fun a p a' q => (hE _).2 ⟨h.2.2.2.2 a (w537404 p) a' (w537404 q), (w995636 _).2
          (w887209 n1.le ((w995636 a).1 ((hE a).1 p).2) ((w995636 a').1 ((hE a').1 q).2))⟩⟩ rfl w085426
    exact no ⟨x, w537404 p, z, w537404 q, r⟩
  push Not at w085426
  have w038366 : V ⊓ w595371 L y = E := le_antisymm (fun x m => (hE x).2 ⟨m.1, w456038 x m.2⟩) (le_inf w537404 (w085426 y ((hE y).2 ⟨le my, w456038 y (w567354 y)⟩)))
  obtain ⟨v, ⟨w573381, ev⟩, -⟩ := w033156 (b := 1) (le my) (add_mem (le my) (V.smul_of_tower_mem ((l : ℤ_[l]) ^ 3) (le ((hN w).1 w383109)))) h.2.2.2.2
    le_rfl n1.le (w038366.symm ▸ w085426) (fun x m => ⟨_, sz x m, (w051035 ((w110838 ny Q).trans w824767) x).trans_eq (one_mul _).symm,
      w475049 x ▸ (w038366.ge (w597002 x m)).2⟩) (by
      rw [one_pow, one_mul, add_sub_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
        Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hj w ▸ w486882 w))
  have w321856 := (w544353 (π' := 0) w573381 fun x m => ⟨w150908 u h (h.2.2.2.2 x m), mul_zero _⟩).2.1
  have w872992 : finrank ℚ_[l] (LinearMap.ker (toLin' (up (U * P)))) ≤ φ.nilRank := ((w562438 (f := v) fun x _ e =>
    norm_le_zero_iff.1 ((w407317 w573381 x).trans_eq (by rw [e, norm_zero]))).symm.trans_le (Submodule.finrank_mono (by
      rintro _ ⟨x, m, rfl⟩
      have := (ev.le ⟨_, w038366.ge ((hE _).2 ⟨w198786 h x, (mulVec_mulVec _ _ _).trans (map_mul up U P ▸ m)⟩), rfl⟩).2
      rw [mulVecLin_apply, mulVec_mulVec, w321856, ← mulVec_mulVec] at this
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      exact w458773.1 this))).trans hc'
  have w746773 : U * P * (U * P) = U * P := w143355 (by
    simp only [map_mul]; exact IsIdempotentElem.mul_of_commute w441057 id h.2.1)
  have a2 : w807418 (ad L ℤ_[l] Y * P) ^ (2 * k + 1 + 1) = w807418 (U * P) := by
    rw [← map_pow]
    refine w549329 ?_
    rw [map_pow, map_mul, map_mul, w679729, Commute.mul_pow w093081, IsIdempotentElem.pow_succ_eq _ h.2.1, ← sub_mul,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, pow_mul, pow_two]
    exact (w962180 ((w791763 zero_le_one).1 h.1) _).trans_lt hk
  have co : ∀ i < φ.nilRank, (w807418 (ad L ℤ_[l] Y * P)).charpoly.coeff i = 0 := fun i m => by
    rw [RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (m.trans_le lo),
      map_zero]
  rcases hc with hc | hc
  · obtain ⟨x, p, q⟩ := SetLike.not_le_iff_exists.1 all
    have n0 : n ≠ 0 := by rintro rfl; exact q (Subsingleton.elim 0 x ▸ zero_mem E)
    have lt := w288699 ln w746773 a2 (ρ := n - 1) fun i m => co i (by omega)
    have := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (toLin' (up (U * P)))) (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_fin_fun]; exact (by omega : n ≤ n - 1 + 1).trans lt))
    exact q ((hE x).2 ⟨p, by rw [← w240368 h p, mulVec_mulVec, ← map_mul]; exact this.ge (x := x) trivial⟩)
  · exact (w288699 ln w746773 a2 fun i m => m.eq_or_lt.elim (fun e => by
      rw [e, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, hc]) (co i)).not_ge w872992

end w581521.w248003.A
