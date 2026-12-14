import P.M58780
import P.M47911

set_option autoImplicit false
noncomputable section
namespace w581521.w747705
open Matrix Complex w581521.w063846

section
variable {n : ℕ} (L : w148367 n) {R S : Type} [CommRing R] [CommRing S]
def w447472 (R : Type) [CommRing R] : w295602 n R →ₗ[R] w427199 n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem w512220 (x y : w295602 n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (w447472 L R) x y
theorem w550753 (x y : w295602 n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (w447472 L R) x y
theorem w758509 (c : R) (x : w295602 n R) : ad L R (c • x) = c • ad L R x := map_smul (w447472 L R) c x
theorem w128633 : ad L R 0 = 0 := map_zero (w447472 L R)
theorem w600122 (φ : R →+* S) (x : w295602 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem w608453 (φ : R →+* S) (x y : w295602 n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← w600122]; exact (φ.map_mulVec _ _ i).symm
theorem v365672 (x y : w295602 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem v511422 (x y : w295602 n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : w295602 n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem w480038 {U U' : w508236 n} {W : Submodule ℝ (w295602 n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', w729349 (ad L ℚ a *ᵥ b) ∈ W) {x y : w295602 n ℝ}
    (hx : x ∈ w398963 U) (hy : y ∈ w398963 U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (w729349 a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (w729349 a) *ᵥ w729349 b = w729349 (ad L ℚ a *ᵥ b) := w608453 L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [w128633, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [w512220, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [w758509, smul_mulVec]; exact W.smul_mem _ a
theorem w627527 {U U' : w508236 n} (h : U ≤ U') : w398963 U ≤ w398963 U' := Submodule.span_mono (Set.image_mono h)
theorem w663332 {U : w508236 n} {x : w295602 n ℚ} (h : x ∈ U) : w729349 x ∈ w398963 U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : w063846} {U : w508236 D.n} {x y : w295602 D.n ℝ} {u ξ η : w295602 D.n ℂ} {a b : ℂ} {N : ℕ} {v : w427199 D.n ℤ}

theorem w372124 (h : y ∈ D.X) : y ∈ w715738 D.L := connectedComponentIn_subset _ _ h
theorem w405687 (h : D.w668408 U y) : D.w496948 U y :=
  ⟨h.1, h.2.1, fun _ hx => w480038 D.L (fun a u b w => w663332 (h.2.1 a u b w)) h.2.2 (w663332 hx)⟩
theorem w365572 (h : D.w496948 U y) (hx : x ∈ w398963 U) : ad D.L ℝ y *ᵥ x ∈ w398963 U :=
  (Submodule.span_le (p := (w398963 U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem w784722 (w924829 : F.w311857) (w497427 : F.w973823) (h : D.w668408 U y) (hx : D.w496948 U x) : x ∈ D.v460018 U y := by
  have n1 := w405687 h
  have w570428 := (w924829 D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (w924829 D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.w481399 U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : w398963 (U ⊔ D.w481399 U) ≤ w398963 U ⊔ w398963 (D.w481399 U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, w087246, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, w663332 p1, _, w663332 w087246, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((w497427 D U y n1).2.1 (U ⊔ D.w481399 U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, w627527 le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, w087246, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', w105579, rfl⟩ := Submodule.mem_sup.1 w'
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, z p p1 q' w105579, v365672 _ q p', z p' p2 q w087246, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (w570428.2.1 q w087246 q' w105579)
  · obtain ⟨p, p1, q, w087246, e⟩ := Submodule.mem_sup.1 (s (w663332 w))
    rw [← e, mulVec_add]
    exact add_mem (w627527 le_sup_left (w365572 n1 p1)) (w627527 le_sup_right (w365572 w570428 w087246))
  · obtain ⟨p, p1, q, w087246, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have w105579 : ad D.L ℝ y *ᵥ q = 0 := w480038 D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 w087246
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, w105579, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (w372124 h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ w365572 n1 (w365572 n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (w627527 le_sup_right a2) (w627527 le_sup_left (sub_mem a1 h.2.2))

def v879687 (N : ℕ) (v : w427199 D.n ℂ) : w427199 D.n ℂ := (N : ℂ) • 1 - v

theorem v345744 (v : w427199 D.n ℤ) {R : Type} [CommRing R] (x : w295602 D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem w987219 (h : D.v547096 U N v) (e : v879687 N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ v015092 U := by
  rw [v879687, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, v345744] at e
  rw [← (v015092 U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span 
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [v337716, w729349, w684624]⟩)

theorem w026602 (h : D.v547096 U N v) (hy : D.w496948 U y) (hx : x ∈ w398963 U) : v879687 N (v.map Int.cast) *ᵥ v337716 x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ w398963 U := by
    rw [hr, v345744]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [w729349, w684624]⟩))
  have r2 : ∀ z ∈ w398963 U, r ⬝ᵥ w825663 D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (w825663 D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • w729349 ((N : ℚ) • w684624 (Pi.single j 1) - w684624 (v *ᵥ Pi.single j 1)) := by
        rw [hr, v345744]; ext i; simp [w729349, w684624, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • w684624 (Pi.single j 1) - w684624 (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, w729349, w825663, of_apply] at this ⊢
      exact_mod_cast this) hz
  have w575353 : r = 0 := by_contra fun e => ((w372124 hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (w365572 hy (w365572 hy r1))))
  rw [v879687, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans w575353) i
  simp only [mulVec, dotProduct, v337716, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem w307075 (y : w295602 D.n ℝ) : D.w046811 y = ofRealHom.mapMatrix (ad D.L ℝ y) := (w600122 D.L ofRealHom y).symm

theorem w206987 (w109143 : w581521.N.w781405) (hx : x ∈ D.X) (h : D.w746031 (v.map Int.cast) x) :
    v879687 N (v.map Int.cast) * D.w046811 x = D.w046811 x * v879687 N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((w109143 D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.w746031 · x) e).mpr h))
  rw [map_mul, map_mul, e, ← w307075] at this
  rw [v879687, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def w654877 (y : w295602 D.n ℝ) (a : ℂ) (u : w295602 D.n ℂ) : Prop := D.w046811 y *ᵥ u = a • u

theorem w778835 (h : y ∈ D.X) : D.w046811 y * (D.w046811 y * D.w046811 y) = -D.w046811 y := by
  rw [← pow_three, w307075, ← map_pow, (w372124 h).1, map_neg]
theorem w910285 (h : y ∈ D.X) : D.w046811 y * D.pm y = -I • D.pm y ∧ D.pm y * D.w046811 y = -I • D.pm y ∧
    D.w046811 y * D.v132842 y = I • D.v132842 y := by
  simp only [pm, v132842, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, w778835 h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem w061928 (h : y ∈ D.X) (u : w295602 D.n ℂ) : w654877 y (-I) (D.pm y *ᵥ u) := by
  rw [w654877, mulVec_mulVec, (w910285 h).1, smul_mulVec]
theorem w624273 (h : y ∈ D.X) (u : w295602 D.n ℂ) : w654877 y I (D.v132842 y *ᵥ u) := by
  rw [w654877, mulVec_mulVec, (w910285 h).2.2, smul_mulVec]
theorem w654877.smul (h : w654877 y a u) (c : ℂ) : w654877 y a (c • u) := by rw [w654877, mulVec_smul, h, smul_comm]
theorem w654877.v480196 (h : w654877 y a u) : w654877 y a (-u) := by rw [w654877, mulVec_neg, h, smul_neg]
theorem w654877.pm (h : w654877 y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem w654877.shift (h : w654877 y a ξ) : D.w046811 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.w046811 y + a • ad D.L ℂ ξ := by
  rw [← w758509, ← h, w046811, v511422, add_sub_cancel]
theorem w654877.w059037 (h : w654877 y a ξ) (h' : w654877 y b u) : w654877 y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [w654877, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem w654877.v665726 (hy : y ∈ D.X) (k : ℤ) (h : w654877 y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (w778835 hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.w046811 y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem w823051 (y : w295602 D.n ℝ) : w654877 y 0 (v337716 y) :=
  (self_eq_neg.1 (v365672 D.L (v337716 y) (v337716 y))).trans (zero_smul ℂ (v337716 y)).symm

theorem w881442 (hy : y ∈ D.X) {ζ : w295602 D.n ℂ} (h1 : w654877 y (-I) ξ) (h2 : w654877 y (-I) η) (h3 : w654877 y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : w654877 y 0 ((1 + D.w046811 y * D.w046811 y) *ᵥ u) := by
    rw [w654877, mulVec_mulVec, mul_add, w778835 hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.w046811 y * D.w046811 y) *ᵥ u + D.pm y *ᵥ u + D.v132842 y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.w046811 y * D.w046811 y + D.pm y + D.v132842 y = 1 by rw [w063846.pm, v132842, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.w059037 (h2.w059037 (h3.w059037 h0))).v665726 hy (-3) (by push_cast; ring) (by norm_num),
    (h1.w059037 (h2.w059037 (h3.w059037 (w061928 hy u)))).v665726 hy (-4) (by push_cast; ring) (by norm_num),
    (h1.w059037 (h2.w059037 (h3.w059037 (w624273 hy u)))).v665726 hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem w633736 (hy : y ∈ D.X) (h1 : w654877 y (-I) ξ) (h2 : w654877 y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := v511422 D.L η ξ
  rw [(h2.w059037 h1).v665726 hy (-2) (by push_cast; ring) (by norm_num), w128633, eq_comm, sub_eq_zero] at c
  simp only [e2, w512220, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    w881442 hy h1 h1 h2, w881442 hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem w116488 (hy : y ∈ D.X) (h : w654877 y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← w633736 hy h.v480196 h, ← w633736 hy h h.v480196, neg_add_cancel, add_neg_cancel]
  simp [e2, w128633]
theorem w003624 (ξ u : w295602 D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem w564451 (h : w654877 y (-I) ξ) : D.e2 ξ *ᵥ v337716 y = v337716 y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ v337716 y = I • ξ := (v365672 _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [w003624, e, mulVec_smul, self_eq_neg.1 (v365672 D.L ξ ξ), smul_zero, smul_zero, add_zero]

end w581521.w747705
