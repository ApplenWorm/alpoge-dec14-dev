import P.M14108
import P.M47845
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G
open Matrix Complex Filter Topology Metric
open w581521.L
section
variable {m : Type} [Fintype m] [DecidableEq m] {a U Z W : Matrix m m ℂ} {c : ℂ}
theorem w265437 (h : a ^ 3 = -a) (e : a * W = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (· * W) h
  simp only [pow_three, mul_assoc, e, mul_smul_comm, neg_mul] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
theorem w251931 (h : a ^ 3 = -a) (e : W * a = c • W) (hc : c ^ 3 + c ≠ 0) : W = 0 := by
  have := congrArg (W * ·) h
  simp only [pow_three, ← mul_assoc, e, smul_mul_assoc, mul_neg] at this
  exact (smul_eq_zero.1 (show (c ^ 3 + c) • W = 0 by linear_combination (norm := module) this)).resolve_left hc
def v424999 (s : ℂ) (a : Matrix m m ℂ) : Matrix m m ℂ := -((2 : ℂ)⁻¹ • (s • a + a ^ 2))
theorem w530062 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) : v424999 s a * a = s • v424999 s a ∧ a * v424999 s a = s • v424999 s a := by
  have h1 : a * (a * a) = -a := (pow_three a).symm.trans h
  simp only [v424999, sq a, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, h1, and_self]
  linear_combination (norm := module) ((2 : ℂ)⁻¹ * hs) • a
theorem w252737 {s : ℂ} (hs : s ^ 2 = -1) (e : a * W = s • W) : v424999 s a * W = W := by
  simp only [v424999, sq a, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_assoc, e]
  linear_combination (norm := module) (-hs) • W
theorem w185156 {s : ℂ} (hs : s ^ 2 = -1) : (2 * s) ^ 3 + 2 * s ≠ 0 := fun h => by
  have : s = 0 := by linear_combination (-1 / 6 : ℂ) * h + (4 / 3 : ℂ) * s * hs
  simp [this] at hs
theorem w520948 (h : a ^ 3 = -a) {s : ℂ} (hs : s ^ 2 = -1) (e : a * U - U * a = s • U) : U * v424999 s a = 0 ∧ v424999 (-s) a * U = 0 := by
  have hs' : (-s) ^ 2 = -1 := by rw [neg_sq, hs]
  refine ⟨w265437 h ?_ (w185156 hs), w251931 h ?_ (w185156 hs')⟩
  · rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, (w530062 h hs).2, smul_mul_assoc, mul_smul_comm]
    module
  · rw [mul_assoc, show U * a = a * U - s • U by rw [← e, sub_sub_cancel], mul_sub, ← mul_assoc, (w530062 h hs').1,
      smul_mul_assoc, mul_smul_comm]
    module
theorem w086625 (h : a ^ 3 = -a) (e : a * U - U * a = -I • U) (g1 : a ^ 2 * Z * a = a * Z * a ^ 2)
    (g2 : a ^ 2 * Z * a ^ 2 = -(a * Z * a)) : v424999 I a * (U * Z - Z * U) = v424999 I a * (U * Z - Z * U) * v424999 I a := by
  have hs : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  obtain ⟨h1, h2⟩ := w520948 h hs e
  rw [neg_neg] at h2
  have h3 : a * (1 - v424999 I a) = -I • v424999 (-I) a := by
    rw [mul_sub, mul_one, (w530062 h I_sq).2, v424999, v424999]
    linear_combination (norm := module) I_sq • a
  have h4 := w252737 (W := U * (1 - v424999 I a)) hs (by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc U a, h3, mul_smul_comm, h1, smul_zero, add_zero,
      smul_mul_assoc])
  have h5 : v424999 I a * Z * v424999 (-I) a = 0 := by
    simp only [v424999, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, g1, g2]
    linear_combination (norm := module) ((-4⁻¹ : ℂ) * I_sq) • (a * Z * a)
  rw [← sub_eq_zero, ← mul_one_sub, mul_sub (v424999 I a), ← mul_assoc, h2, zero_mul, zero_sub, neg_mul, ← mul_assoc, mul_assoc _ U,
    ← h4, ← mul_assoc, h5, zero_mul, neg_zero]
end
variable {n : ℕ} {L : w148367 n} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem w398178 {x : Fin n → ℝ} (hx : x ∈ w715738 L) {T u : Fin n → ℂ} (e : ad L ℂ T *ᵥ u = -I • u) (z : Fin n → ℂ) :
    2 * (v424999 I (ad L ℂ T) * ad L ℂ (ad L ℂ u *ᵥ z)).trace + u ⬝ᵥ w825663 L ℂ *ᵥ z = 0 := by
  have h1 := w519622 (L := L) u T z
  rw [w605519 u T, e, w891079 T] at h1
  generalize ad L ℂ u *ᵥ z = y at h1 ⊢
  have h2 : (ad L ℂ T ^ 2 * ad L ℂ y)ᵀ * w825663 L ℂ = -(w825663 L ℂ * (ad L ℂ y * ad L ℂ T ^ 2)) := by
    simp only [sq, transpose_mul, mul_assoc, w003932, mul_neg]
    simp only [← mul_assoc, w003932, neg_mul, mul_neg, neg_neg]
  have hk : IsUnit (w825663 L ℂ).det := (w084195 hx).isUnit
  have h3 := congrArg (fun M => (M * (w825663 L ℂ)⁻¹).trace) h2
  simp only [mul_nonsing_inv_cancel_right _ _ hk, trace_transpose, neg_mul, trace_neg] at h3
  rw [trace_mul_cycle, nonsing_inv_mul _ hk, one_mul, trace_mul_comm (ad L ℂ y)] at h3
  simp only [v424999, neg_mul, smul_mul_assoc, add_mul, trace_neg, trace_smul, trace_add, smul_eq_mul, neg_smul, neg_neg,
    smul_dotProduct] at h1 ⊢
  linear_combination (-I) * h1 - 2⁻¹ * h3 + (u ⬝ᵥ w825663 L ℂ *ᵥ z) * I_sq
variable (L κ) in
def w284578 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] Matrix (κ → Fin n) (κ → Fin n) R :=
  LinearMap.mk₂ R (fun u z => (2 : R) • w387857 κ (ad L R (ad L R u *ᵥ z)) + (u ⬝ᵥ w825663 L R *ᵥ z) • 1)
    (fun _ _ _ => by simp only [w512220, add_mulVec, map_add, add_dotProduct]; module)
    (fun _ _ _ => by simp only [w758509, smul_mulVec, map_smul, smul_dotProduct, smul_eq_mul]; module)
    (fun _ _ _ => by simp only [w512220, mulVec_add, map_add, dotProduct_add]; module)
    (fun _ _ _ => by simp only [w758509, mulVec_smul, map_smul, dotProduct_smul, smul_eq_mul]; module)
theorem w600122 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin n → R) :
    (ad L R u).map f = ad L S (f ∘ u) := by
  ext i j
  simp [ad, Matrix.sum_apply]
theorem w490366 {S : Type} [CommRing S] (f : ℤ →+* S) (u z : Fin n → ℤ) :
    (w284578 L κ ℤ u z).map f = w284578 L κ S (f ∘ u) (f ∘ z) := by
  have h1 : f ∘ (ad L ℤ u *ᵥ z) = ad L S (f ∘ u) *ᵥ (f ∘ z) := funext fun i => by
    rw [← w600122]; exact RingHom.map_mulVec f _ _ i
  have h2 : f (u ⬝ᵥ w825663 L ℤ *ᵥ z) = (f ∘ u) ⬝ᵥ w825663 L S *ᵥ (f ∘ z) := by simp [dotProduct, mulVec, w825663]
  rw [w284578, w284578, LinearMap.mk₂_apply, LinearMap.mk₂_apply, ← h1, ← h2, ← w600122, ← w032287]
  ext I J
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat, one_apply,
    apply_ite f, map_one, map_zero]
theorem w471526 {R : Type} [CommRing R] {g g' : Matrix (Fin n) (Fin n) R} (h : w954675 L g) (e : g * g' = 1) (u z : Fin n → R) :
    w687699 κ g * w284578 L κ R u z = w284578 L κ R (g *ᵥ u) (g *ᵥ z) * w687699 κ g := by
  have h1 : (g *ᵥ u) ⬝ᵥ w825663 L R *ᵥ g *ᵥ z = u ⬝ᵥ w825663 L R *ᵥ z := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.w825663 e]
  simp only [w284578, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h1, ← h.w059037,
    w236454 (h _)]
theorem w789671 {R p : Type} [CommRing R] {W : Matrix p (κ → Fin n) R} {u : Fin n → R}
    (h : ∀ i, W * w284578 L κ R u (Pi.single i 1) = 0) (z : Fin n → R) : W * w284578 L κ R u z = 0 := by
  rw [pi_eq_sum_univ' z, map_sum, Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Matrix.mul_smul, h, smul_zero]

theorem w116488 (D : w063846) {Z : w295602 D.n ℂ} (h : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have h1 : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans h
  simp only [w063846.e2, w846479, sq, neg_mul, mul_neg, neg_neg, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, mul_assoc, h1, mul_zero, smul_zero]
  module
theorem w566575 (u v : Fin n → ℝ) : v337716 (u + v) = v337716 u + v337716 v := funext fun _ => ofReal_add _ _
theorem w807479 (u v : Fin n → ℝ) : ad L ℂ (v337716 u) *ᵥ v337716 v = v337716 (ad L ℝ u *ᵥ v) := by rw [w108612, w801708]
theorem w302944 {g : Matrix (Fin n) (Fin n) ℝ} (h : w954675 L g) : w954675 L (g.map ofRealHom) := fun x => by
  have h1 : ∀ v, g.map ofRealHom * ad L ℂ (v337716 v) = ad L ℂ (g.map ofRealHom *ᵥ v337716 v) * g.map ofRealHom := fun v => by
    have := congrArg (·.map ofRealHom) (h v)
    simp only [Matrix.map_mul] at this
    rw [show g.map ofRealHom *ᵥ v337716 v = _ from (w801708 g v).symm, w108612, w108612]
    exact this
  rw [show x = v337716 (fun i => (x i).re) + I • v337716 fun i => (x i).im from funext fun i => by simp [v337716, mul_comm I]]
  simp only [w512220, w758509, mulVec_add, mulVec_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]

theorem w030417 (aut : N.w781405) (D : w063846) {x h : w295602 D.n ℝ} (t : w279396 D.L x h) : ∃ η : w295602 D.n ℂ, ad D.L ℂ η ^ 3 = 0 ∧
    D.e2 (-η) * D.v132842 x = D.v132842 x ∧ η = v337716 h + I • v337716 (ad D.L ℝ h *ᵥ x) ∧
    ∀ u ∈ w654877 D.L h 1, ad D.L ℂ (D.e2 η *ᵥ v337716 x) *ᵥ v337716 u = -I • v337716 u := by
  obtain ⟨η, hη⟩ : ∃ η, η = v337716 h + I • v337716 (ad D.L ℝ h *ᵥ x) := ⟨_, rfl⟩
  have cn : ∀ v : w295602 D.n ℝ, v337716 (-v) = -v337716 v := fun v => funext fun _ => ofReal_neg _
  have h1 : ad D.L ℂ (v337716 x) *ᵥ η = I • η := by
    rw [hη, mulVec_add, mulVec_smul, w807479, w807479, t.v728589, w605519 x h, cn]
    linear_combination (norm := module) (-I_sq) • v337716 (ad D.L ℝ h *ᵥ x)
  have hm : -x ∈ w715738 D.L := ⟨by rw [w846479, Odd.neg_pow (n := 3) ⟨1, rfl⟩, t.mem.1], by rw [w846479, neg_sq]; exact t.mem.2⟩
  have h2 : ad D.L ℂ η ^ 3 = 0 := ((aut ⟨D.n, D.L, -x, hm⟩).2.2 _ (mem_connectedComponentIn hm)).2.1 η (by
    simp only [w063846.pm, w063846.w046811, cn, w846479, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, neg_mulVec, h1, mulVec_neg,
      mulVec_smul]
    linear_combination (norm := module) (-I_sq) • η)
  have h3 := (w520948 (w178239 t.mem) I_sq (U := ad D.L ℂ η) (by rw [← w343292, h1, w758509])).1
  refine ⟨η, h2, ?_, hη, ?_⟩
  · show _ * v424999 I _ = v424999 I _
    simp only [w063846.e2, w063846.w046811, w846479, sq, add_mul, one_mul, neg_mul, smul_mul_assoc, mul_assoc, h3, neg_zero, mul_zero,
      smul_zero, add_zero]
  have h4 : D.e2 η *ᵥ v337716 x = v337716 (x + ad D.L ℝ h *ᵥ x) - I • v337716 h := by
    rw [w063846.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w605519 η, h1, mulVec_neg,
      mulVec_smul, w567354, w566575, hη]
    linear_combination (norm := module) (-I_sq) • v337716 (ad D.L ℝ h *ᵥ x)
  have e := w116488 D h2
  have h5 : ad D.L ℂ (D.e2 η *ᵥ v337716 x) ^ 3 = -ad D.L ℂ (D.e2 η *ᵥ v337716 x) := by
    rw [w954675.w819044 ((aut D).1 η h2).2 e, ← neg_mul, ← mul_neg, ← w178239 t.mem]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), mul_eq_one_comm.1 e, one_mul]
  rw [h4] at h5 ⊢
  obtain ⟨p, hp, q, hq, e1, -⟩ := t.v153280
  have w911673 : ∀ u ∈ w654877 D.L h 1, ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u ∈ w654877 D.L h 1 ∧
      ad D.L ℂ (v337716 (x + ad D.L ℝ h *ᵥ x) - I • v337716 h) *ᵥ v337716 u = v337716 (ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) *ᵥ u) - I • v337716 u :=
    fun u hu => ⟨by
      rw [w719129, v511422, w719129.1 hu, mulVec_smul, mulVec_add (ad D.L ℝ h), add_eq_right, e1, mulVec_add, w719129.1 hp,
        w719129.1 hq, show p + q + ((1 : ℝ) • p + (-1 : ℝ) • q) = (2 : ℝ) • p by module, w758509, smul_mulVec,
        t.w641148 (w497292 hp hu) (by norm_num), smul_zero], by
      rw [w550753, w758509, sub_mulVec, smul_mulVec, w807479, w807479, w719129.1 hu, one_smul]⟩
  intro u hu
  have h7 := congrArg (· *ᵥ v337716 u) h5
  obtain ⟨a1, w747348⟩ := w911673 u hu
  obtain ⟨a2, w583709⟩ := w911673 _ a1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, w747348, w583709, (w911673 _ a2).2] at h7
  generalize ad D.L ℝ (x + ad D.L ℝ h *ᵥ x) = S at *
  have w376869 : S *ᵥ S *ᵥ u = 0 := funext fun i => by
    have := congrArg im (congrFun h7 i)
    simp only [v337716, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im, neg_im, sub_re, mul_re, I_re,
      I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  have w004267 : S *ᵥ u = 0 := funext fun i => by
    have := congrArg re (congrFun h7 i)
    simp only [w376869, mulVec_zero, Pi.zero_apply, v337716, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, sub_im, mul_im,
      neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] at this
    show _ = (0 : ℝ)
    linarith
  rw [w747348, w004267, show v337716 (0 : w295602 D.n ℝ) = 0 from funext fun _ => ofReal_zero, zero_sub, neg_smul]

end w581521.w964983.G
