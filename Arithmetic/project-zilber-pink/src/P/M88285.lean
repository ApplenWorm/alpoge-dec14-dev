import P.M47403

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
variable {D : w063846} {T C : ℕ} {x y h : w295602 D.n ℝ} {t : w427199 D.n ℚ}

theorem w933095 (c : 3 ≤ C) (s : w421579 D T C y x h) (a : N.v298013 D (w093127 t)) (d : w921278 T t) (e : w093127 t *ᵥ y = y) : w093127 t *ᵥ h = h := by
  obtain ⟨q, q0, w087246, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := w659545 s
  have S' := v481252 S B.1 (lie_self h)
  refine S'.v062926 (t := (w093127 t).mulVecLin) (w655173 a) (w638486 a) (fun v => (w794291 a _ v).symm.trans (congrArg (v401834 D · _) e))
    fun i j l => by_contra fun z => ?_
  have w456038 := (w955569 (w851700 (w386199 (P := P) j) (w627196 d (w386199 (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.w433707 _ _)
  have w475049 := w187285 a (w790841 D h x) (w007793 P i) (w007793 P i)
  have w303567 := fun i => (w426179 S (some i) (w973318 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.v280951 (some i)
  have w824431 := S.w938749 (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast w087246
  have w353047 : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at w475049
  rw [w857025, w475049] at w456038
  replace w456038 := w456038.trans (mul_le_mul (w303567 j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (w303567 i) (S'.C.w374192 _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.w374192 _)) (by positivity))
  have w629055 := ((mul_le_mul_of_nonneg_right w456038 (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) w353047 2)
  nlinarith

theorem w584989 : w827736 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => w933095 c s a.1⟩

theorem v037707 (h x : w295602 D.n ℝ) : w790841 D (-h) (w790841 D h x) = x := by simpa only [neg_neg] using (w530703 D).inv (-h) x

theorem w054271 {g : w427199 D.n ℝ} (a : N.v298013 D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ w790841 D h y = w790841 D h y :=
  (w530703 D).w457624 h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [w638486 a, e, m]) y k

theorem w410405 (s : w421579 D T C y x h) {Z : ℕ} (k : w739545 D Z y) (v : w295602 D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := w659545 s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine w173253 S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have w456038 := (w192420 k (w386199 i) ((w007793 P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((w426179 S (some i) (w973318 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at w456038
  linarith

theorem w377640 (u : w905967) : w335350 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, w087246, w807418⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (w873925 a).1
  have e := w933095 le_rfl S r ⟨q, q0, by omega, w807418⟩ m.2
  obtain ⟨P, b, ψ, -, K, w445233⟩ := w659545 S
  refine ⟨x, ⟨K.1, ?_⟩, K.w717044 (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := w054271 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [w445233, v037707] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have w823203 : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have w456038 := (w410405 S k y).trans (w052607 Y (w052607 Y (i := 1) (by rw [pow_one]; linarith) w823203 T.cast_nonneg)
    ((w544884 (w915505 m.1)).trans (w548571 l Y)) ((w130284 m.1).w374192 _))
  have w475049 := w533347 Y w456038 (((w544884 (w915505 K.1)).trans (w548571 l Y)).trans (w487574 Y (by omega)))
  rw [v974390, w564210]
  linarith [w533347 Y w475049 w475049, (w130284 K.1).w011492 y x]

theorem w354261 : w819412 := fun _ u _ => w377640 u

end w581521.w926680.U
