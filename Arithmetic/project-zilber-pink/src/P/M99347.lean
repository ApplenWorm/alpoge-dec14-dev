import P.M34433
import P.M21187
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872)
open w964983 (w379299 v376252 w595371 w731612 v930430)
open w964983.P (v879687 E w350410)
open N (v298013 w165337)
open Z.w384949 (w731153 w104969 w562004 w568519 w818455 w310978)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := w581521.H.w933133.w971975 i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := w581521.H.w933133.w971975 i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem w645033 {n : ℕ} {P A A' : w427199 n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (v879687 P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (v879687 P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (v879687 P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', v879687, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (w295602 n ℂ)) : ∃ P : w427199 n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : w427199 n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : w063846} {z : w295602 D.n ℝ} {q : ℝ} {x y : w295602 H.n ℝ} {a b : ℕ} {c : w427199 D.n ℝ} {g' : w427199 H.n ℝ} {γ : w473129 D.n}
theorem w695041 (r : w379299 D c) : w842049 D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [w611040, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (w586945 r).w825663]⟩
theorem v791575 (r : w379299 D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : w295602 D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (w444814 (show (D.w569409 D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.w569409 D.y₀ * c = D.w569409 D.y₀ := by
    have := w964983.P.w713683 r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.w569409 D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.w569409 D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← w709852, ← w709852, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem v395425 (m : γ ∈ D.w499190 3) : ∃ B : w427199 D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((w229411 D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem w101469 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : w842049 H D φ z q) (cn : w731612) (k : w738794) : ∃ u ∈ H.w414667, (fun y => (u y)⁻¹) ∈ H.w414667 ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * v376252 (w964983.P.w744003 (h.mem _ w350410)) (φ *ᵥ x + z) = v376252 D (φ *ᵥ x + z) ∧ ∀ g y, v298013 D g →
      w165337 D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.w825404 g (φ *ᵥ x + z) = (w964983.P.w744003 (h.mem _ w350410)).w825404 g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := w568519 (h.mem _ w350410)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.v153197]
  have j : ∀ M x, (w964983.P.w744003 (h.mem _ w350410)).w825404 M x = D.w825404 (i.w391106 M) (G' *ᵥ x) := fun M x =>
    (i.w825404 (m := w964983.P.v749107 (h.mem _ w350410)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, w595371 D (G' *ᵥ x) = i.w391106 (w595371 (w964983.P.w744003 (h.mem _ w350410)) x) := i.w595371 (m := w964983.P.v749107 (h.mem _ w350410)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (w964983.P.w744003 (h.mem _ w350410)).w825404 M x * w917840 D G' x = D.w825404 (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← w129199 r' m, i.w343873, mul_assoc, w310978 e, mul_one]
  have w802905 : ∀ x ∈ D.X, (w964983.P.w744003 (h.mem _ w350410)).w825404 (G.map ofReal) x * w917840 D G' x = 1 := fun x m => by
    rw [o x m, i.w382967, w964983.P.w827375 cn m]
  refine ⟨fun y => w917840 D G' (φ *ᵥ y + z), h.w414667 k (w964983.P.w006277 cn (G'.map ofReal)), w964983.P.w887782
    (h.w744003.w414667 k (w964983.P.w006277 (D := w964983.P.w744003 (h.mem _ w350410)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (w802905 _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (w802905 _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← w900572 r' (h.mem x m), w964983.v376252, w964983.v376252, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem w532367 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : w842049 H D (w343542 φ) z q) (cn : w731612) (bs : D.y₀ = w343542 φ *ᵥ H.y₀ + z) (w085426 : b * q = a)
    (m : γ ∈ D.w499190 3) (m' : g' ∈ w997872 H) (i : w656176 ℝ γ * w343542 φ = w343542 φ * g' ∧ w656176 ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    w917840 D (w656176 ℝ γ) (w343542 φ *ᵥ y + z) ^ (b * n.factorial) = w917840 H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs w085426 m'
  obtain ⟨B, hB⟩ := v395425 m
  have u := L.w425014.1.1.1
  have r := w562004 (w818455 (((w229411 D 3).1 γ).1 m).1) (w964983.P.w049875 L.w425014.1)
  have c1 : w656176 ℝ γ * g⁻¹ * w343542 φ = w343542 φ * (1 : w427199 H.n ℝ) ∧ (w656176 ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.w425014.2.1.1 ▸
    w206999 i.1 (w842948 L.w507647.1 u L.w425014.2.1.1), by rw [← L.w507647.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.w507647.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (w656176 ℝ γ) u
  have w383179 := w709852 (w656176 ℝ γ) g⁻¹
  generalize w656176 ℝ γ * g⁻¹ = c at r c1 c0 w383179
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, w678249 c1, one_mulVec]
  have w915672 : ∀ Z, c.map ofReal *ᵥ (w343542 φ).map ofReal *ᵥ Z = (w343542 φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← w709852, c1.1, Matrix.mul_one]
  have w905775 := (congrArg (Matrix.map · ofReal) c0).symm.trans (w709852 c g)
  generalize hG : (w656176 ℝ γ).map ofReal = G at w905775 w383179
  have w731638 : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [w656176, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, w397177 D ((w343542 φ).map ofReal) P → P * G * P = G * P → ‖(v879687 P G).det‖ = 1 := fun P p s => by
    have t := w645033 p.1 (L.st P p).1 (L.st P p).2 (w310978 (nonsing_inv_mul g u))
    rw [w905775, w472009 p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact w789232 (Submonoid.unitSphere ℂ) p.1 (by rw [w383179, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (v791575 r c2 v0 e)
  have d2 : ∀ P, w397177 D ((w343542 φ).map ofReal) P → P * G * P = G * P → (v879687 P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := w789232
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := v485831.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [w731638, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [w656176]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((w343542 φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((w343542 φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, w343542]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, v879687, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← v879687, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (v879687 (D.v132842 D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    w789232 (MonoidHom.mker (powMonoidHom n.factorial)) (w964983.P.w529629 w350410) (by
      have := (w695041 r).v132842 D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, w964983.P.w529629 w350410]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← w555077 t, ← mulVec_smul, ← k]; rfl
      have p : w397177 D ((w343542 φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((w695041 r).w392082 _).1, w915672])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [w905775, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [w905775, w472009 p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (w551563 p.1 s k).resolve_right fun ⟨w, w579066, w247127, w187560⟩ => d (smul_left_injective ℂ w579066 (w187560.symm.trans ((p1 w).1 w247127)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (v485831.2 ⟨v, v0, show v879687 P (c.map ofReal) *ᵥ v = μ • v by
        rw [v879687, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have w223984 := L.w425014.2.2 y hy
  rw [w917840, hG, w905775, w129199 L.w425014.1 (h.mem y hy), mul_pow, pow_mul (w917840 _ _ _), L.j y hy, ← pow_mul, w678249 L.w507647, w964983.P.w917342,
    w964983.P.w195088 (N := c.map ofReal) (by
      have := (w964983.P.w667821 w172982 w337615 (h.mem _ w223984)).2.2
      rw [E, congrArg D.co bs, h.co w350410 w223984] at this ⊢
      rw [← (w695041 r).e2, w915672, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end w581521.w569026.w544176
