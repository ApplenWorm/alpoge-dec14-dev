import P.M69643
import P.M89270
import P.M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex Filter Topology
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371 w731612)
open w964983.P (w963817 w893910 w733844 w099627 w006277 w350410 v207317 v834731)
open Z.w856118 (v905798)
section w004078
variable {D : w063846} {x y z : w295602 D.n ℝ} {c k : ℕ} {γ : w473129 D.n} {ι : Type}
theorem w823219 (h : w995911) : w961785 (w185926 := (w399838.w930260.v836415 17)) (Sₜ := w399838.w930260.w632472.top) w603031 := fun n => (h n).v817128 fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 w575353 w484959 sep w278090 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(w687699 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, w233945]))]
  refine a.2 D l δ R k _ x hx d0 d1 w575353 w484959 fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, w278090 i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
attribute [local irreducible] w687699 v974390 w964983.v376252 w063846.w825404
variable (cn : w731612) (w193343 : w738794)
include cn
include w193343
end w004078
set_option maxHeartbeats 1000000 in
theorem w506576 (cn : w731612) (w130284 : v783488.w832119) : w531133 := fun w193343 nu ta w398810 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := w823219 ta n
  obtain ⟨w930378, w398810⟩ := w398810 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hK
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hA
  refine ⟨4 * w930378 + A + K, fun D X hn hs hX Z k y b ℓ w456816 hk hb hl => ?_⟩
  have hy : y ∈ D.X := w456816.1
  have N : w848284 c₀ D := fun x a y b => let ⟨u1, w780697, w991243, u4, _⟩ := nu D hn x a y b
    ⟨u1, w780697, w991243, ((w193343 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ w930378 := ⟨_, rfl⟩
  rw [← hW] at hk
  have w926680 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have w176945 : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have w784683 : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have w500368 : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * w930378) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left w926680 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * w930378) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * w930378 + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have w449211 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have w639194 : c₂ ≤ k := by omega
  have w240333 : c₀ * c₂ * 2 ≤ k := by omega
  have w886891 : c₀ ≤ k := by omega
  have w456038 : 1 ≤ k := by omega
  have w122443 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨w062698, w351038⟩ : ∃ w062698 : ℝ, w062698 = ((X : ℝ) + Z + 2) ^ w930378 := ⟨_, rfl⟩
  have w559282 : (T : ℝ) = w062698 := by rw [w351038, hT, hW]; push_cast; ring
  have w418446 : 0 < w062698 := w559282 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have w517873 : 1 ≤ w062698 := w559282 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = w062698⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 w418446
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ w517873
  have w377660 : (1 : ℝ) ≤ k := by exact_mod_cast w456038
  have w451517 : 1 ≤ (k : ℝ) * δ := by
    have : w062698 ≤ k := w559282 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ w418446, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ w451517 (by positivity)]) _
  have w991054 : ∀ γ : w473129 D.n, γ ∈ D.w499190 3 → γ ≠ 1 → δ ≤ v974390 D y (v089970 γ y) := fun γ m ne => by
    have := ((w398810 D X hn hs hX 3 Z y w456816).2 γ m ne (dvd_refl 3)).1
    rw [← w351038] at this
    refine le_of_mul_le_mul_left ?_ w418446
    rw [hδ, mul_inv_cancel₀ w418446.ne']
    exact this
  have w787915 : ∀ γ γ' : D.w499190 3, γ ≠ γ' → δ ≤ v974390 D (v089970 γ.1⁻¹ y) (v089970 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← w454916 cn (v905798 γ.2), ← w963817, ← w963817, mul_inv_cancel, v834731]
    exact w991054 _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have w355979 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.w499190 3)) (x : w295602 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ v974390 D x (v089970 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(w687699 D x (v089970 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx w575353 w484959 w278090 => ta D hn (D.w499190 3) (fun γ => v089970 γ.1⁻¹ y) δ R k' s x hx d0 d1 w575353 w484959
      (fun γ => ⟨w893910 (v905798 (inv_mem γ.2)) hy, fun γ' ne => w787915 γ γ' ne⟩) w278090
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, w911673, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (w911673.trans ?_))
    calc (c₀ : ℝ) * min 1 (v974390 D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : w295602 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have w279863 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.w414667 := ⟨((w193343 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact w279863 x hx⟩
  have w942729 : Summable fun γ : D.w499190 3 => √(w687699 D D.y₀ (v089970 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      w355979 0 (c₂ * 2) s _ w350410 le_rfl (by omega) fun _ _ => w158901 w350410
  have w507285 : ∀ x ∈ D.X, 0 < √(v376252 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have w482155 : ∀ x ∈ D.X, ∀ γ : D.w499190 3, ‖ψ (v089970 γ.1 x) * w789056 k y γ.1 x‖ * √(v376252 D x ^ k) ≤
      (1 + c₀) * √(w687699 D x (v089970 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (w148747 cn w193343 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (w279863 _ (w893910 (v905798 γ.2) hx)) (Real.sqrt_nonneg _)
  have w986635 : ∀ x ∈ D.X, Summable fun γ : D.w499190 3 => ψ (v089970 γ.1 x) * w789056 k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      w355979 0 k s x hx le_rfl w639194 fun _ _ => w158901 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(v376252 D x ^ k)))
      fun γ => (le_div_iff₀ (w507285 x hx)).2 (w482155 x hx γ)
  refine ⟨fun x => ∑' γ : D.w499190 3, ψ (v089970 γ.1 x) * w789056 k y γ.1 x,
    w564394 cn w193343 w130284 N p0 le_rfl hy (e := c₂) w240333 w942729 hψ w279863, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (w986635 x hx).hasSum.mul_right (√(v376252 D x ^ k) : ℂ)
    have := w815454 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact w482155 x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (w355979 0 k s x hx le_rfl w639194 fun _ _ => w158901 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * w930378 + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * w930378 + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have w825419 : v974390 D y x ≤ 1 / k ^ 2 := w169235.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have w219224 : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have w824431 : 4 * w062698 ≤ (k : ℝ) := by rw [← w559282]; exact_mod_cast w122443
      rw [hδ, show w062698⁻¹ / 4 = 1 / (4 * w062698) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have w892431 : v974390 D y x ≤ 1 := w825419.trans (w219224.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have w669257 : 0 ≤ R := hR ▸ by positivity
    have w278090 : ∀ γ : D.w499190 3, γ ≠ 1 → R ≤ v974390 D x (v089970 γ.1⁻¹ y) := fun γ ne => by
      have a := w991054 _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : v974390 D y (v089970 γ.1⁻¹ y) ≤ 2 * v974390 D y x + 2 * (2 ^ c₀ * v974390 D x (v089970 γ.1⁻¹ y)) := N.w697829 hy hx w892431
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.w825404 (w595371 D y) x ^ k / (√(v376252 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have w847787 := ((w193343 D y hy).2.2.1 x hx).2.1
    have s0 : (√(v376252 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (w507285 y hy).ne'
    have h1 : w789056 k y 1 x * G = 1 := by
      rw [hG, w789056, show v930430 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have w902116 : ‖G‖ * √(w687699 D x y ^ k) = √(v376252 D x ^ k) := by
      have t1 := (w148747 (k := k) cn w193343 (one_mem (D.w499190 3)) hx hy).2
      rw [inv_one, w964983.P.v834731] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ w687699 D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have w087246 : 0 ≤ v974390 D y x := w158901 hy
      have w105579 : (1 + v974390 D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have w358612 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast w886891) (by positivity)
      have e1 : (1 + v974390 D y x) ^ (c₀ * k) ≤ 3 := w105579.trans (w769826 (by positivity) w358612)
      have w575353 : 0 ≤ w687699 D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ w687699 D x y ^ k * (1 + v974390 D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have w694113 : w687699 D x y ^ k * (1 + v974390 D y x) ^ (c₀ * k) ≤ w687699 D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 w575353
      linarith
    have sr : 1 / 2 ≤ √(w687699 D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.w499190 3, ‖ψ (v089970 γ.1 x) * w789056 k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(w687699 D x (v089970 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact w423400 (norm_nonneg _) (norm_nonneg _) sr (by rw [w902116]; exact w482155 x hx γ)
    have h := (w986635 x hx).hasSum.mul_right G
    have t1 : ψ (v089970 (1 : D.w499190 3).1 x) * w789056 k y (1 : D.w499190 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, v834731, mul_assoc, h1, mul_one]
    have key := w815454 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.w499190 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((w355979 R k (s.erase 1) x hx w669257 w639194 fun γ m => w278090 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have w844658 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := w298511 K V k K1 w844658 (le_of_eq_of_le (by rw [hA, hV]; ring) w500368)
    have w739699 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact w488554 w062698 T c₀ c₂ w559282 w418446 p2
    have w943703 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact w245075 K V k c₀ c₂ R w739699 w943703 ar w456038
end w581521.w926680
