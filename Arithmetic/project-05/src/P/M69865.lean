import P.M98897
import P.M40162
import P.M47095

section

open w403962.w732699
namespace w595962

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : w340506 (Fin h)}
  {B B' : w340506 (Fin h) → w340506 (Fin h) → ℝ} {F G : w340506 (Fin h) →
    ℂ} {v w : w340506 (Fin h) →ₗ[ℝ] w340506 (Fin h)}

namespace v377743

theorem mono {R' : Subring ℂ} (b : v377743 r W κ R) (le : R ≤ R') : v377743 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem w811787 (b : v377743 r W κ R) (hx : w221534 x)
    (hz : w221534 z) (t : ℤ) : w244397 (t * w040172 x z) ∈ R := by
  obtain ⟨q, e⟩ := w418121 hx hz
  simpa [e] using b.2.1 (t * q)

theorem w070338 (b : v377743 r W κ R) (hx : w221534 x) : κ * w498431 W x ∈ R := by
  obtain ⟨a, rfl⟩ := w840024 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - w560311 c)).2.1 c

theorem v066753 (b : v377743 r W κ R) (hx : w221534 x) :
    ∃ l, ∃ u ∈ R, u * (κ * w498431 W (x + v422919 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := w840024 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨w881019 c, _, h₁, ?_⟩
  rw [v422919, ← w881204, ← w456299,
    ← w519803]
  exact div_mul_cancel₀ _ h₀

theorem w873625 (b : v377743 r W κ R) (k₀ : k ≠ 0) (hx : w221534 x) (l) :
    w512159 W κ k x l ∈ R := by
  have u : w221534 (v422919 k l) := w899225 (w545310 l) k₀
  rw [w512159, w360844, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.w811787 u hx 1) (b.w070338 (w850087 hx u))

theorem v916542 (b : v377743 r W κ R) (hW : w021954 W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : v892385 (Fin h) k,
    ∀ z, w512159 W κ k z l = u * w512159 W κ k z (w881019 c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := w158364 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show w881019 (0 : v892385 (Fin h) k) = 0 by
    ext <;> simp [w881019], zero_add, zero_add] at hm
  have e₁ : v422919 k l = w680086 c + w099752 m := by
    rw [v422919, hm, w340534, w896139, smul_add,
      w881204, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := w089151 1 (w680086 c) (w099752 m) (w498431 W)
  rw [hW.w065110, w001789, ← w667545,
    ← inv_smul_eq_iff₀ (w232323 _)] at e₂
  refine ⟨_, R.mul_mem (b.w811787 (w545310 m)
    (w853369 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [w512159, w512159, e₁, ← e₂, v422919,
    ← w881204]
  simp only [Pi.smul_apply, smul_eq_mul, w244397, ← Complex.exp_neg]
  push_cast
  ring_nf

end v377743

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : w340506 (Fin h)}
  {B B' : w340506 (Fin h) → w340506 (Fin h) → ℝ} {F G : w340506 (Fin h) →
    ℂ} {v w : w340506 (Fin h) →ₗ[ℝ] w340506 (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {N Q' : w340506 (Fin g) →ₗ[ℝ] w340506
    (Fin h)} {Q : w340506 (Fin h) →ₗ[ℝ] w340506 (Fin g)}
  {q : ℕ}

private theorem w138792 (n : ℕ) (s : ℂ) : w244397 (n * s) = w244397 s ^ n := by
  rw [w244397, mul_left_comm, Complex.exp_nat_mul, w244397]

private theorem w086673 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    w099752 (k • m) = k • w099752 m := by
  ext <;> simp [w099752]

private theorem w772980 {d d' : ℝ} (hF : w547856 W d F)
    (hG : w547856 W d' G) : w547856 W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, w928827]
  ring

private theorem w947094 (hF : w547856 W 1 F) (n : ℕ) :
    w547856 W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, w138792,
    Complex.ofReal_one, one_mul]

private theorem w061473 (hW : w021954 W) (κ : ℂ) (k : ℕ) (l) :
    w547856 W 1 (w512159 W κ k · l) :=
  (hW.w515119.w360844 hW _).smul κ

private theorem w224059 {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : w021954 Ω) {d : ℝ}
    {H : w340506 (Fin g) → ℂ} (hH : w547856 Ω d H)
    {T : w340506 (Fin h) → w340506 (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      w635763 Ω (T a) = M *ᵥ w635763 W a)
    (hB : ∀ a b, B a b = d * w040172 (T a) (T b)) :
      ∃ (v : w340506 (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = w244397 (v a ⬝ᵥ w635763 W a) * f (w635763 W a)) ∧
        ∀ a b, v a ⬝ᵥ w635763 W b = v b ⬝ᵥ w635763 W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (w903786 (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [w062911 w976298.1 (T a), Complex.ofReal_mul, mul_add]

private theorem w118880 (hW : w021954 W) (k₀ : k ≠ 0) (z : w340506 (Fin h))
    (l m) :
    w244397 (w040172 (k • w099752 m) z) * w512159 W κ k
      (z + k • w099752 m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * w512159 W κ k z l := by
  have e₁ : w244397 ((2 * w040172 (v422919 k l) (w099752 (k • m)) : ℝ) : ℂ) = 1 := by
    rw [v422919, w086673, ← Nat.cast_smul_eq_nsmul ℝ, w478646,
      w844390,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), w699023,
        ← w487193 (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : w244397 (w040172 (w099752 (k • m)) z) * w244397
    (-(w040172 (w099752 (k • m)) z : ℝ)) = 1 := by
      rw [← w928827, add_neg_cancel, w922061]
  rw [← w086673, w512159, w512159, w060287 hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * w360844 1 (v422919 k l)
    (w498431 W) z) * e₃

private theorem w426358.v247755 (w573381 : w426358 W v) (k₀ : k ≠ 0) (l) :
    w221534 (v (v422919 k l)) := by
  obtain ⟨m, hm⟩ := w573381.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, v422919, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem w094033.mul (hF : w094033 W R r t B F) (hG : w094033 W R r t' B' G) :
    w094033 W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.w499379
  obtain ⟨v', f', hf', e', s'⟩ := hG.w499379
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, w928827, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, w928827, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem w094033.pow (hF : w094033 W R r t B F) (n : ℕ) : w094033 W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [w922061], by simp⟩, by
      simp [w922061], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem w094033.w479072 (hF : w094033 W R r t B F) (hW : w021954 W) (hB : ∀ a b,
    B a b = n * w040172 a b) : w547856 W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.w499379
  obtain ⟨P, hP⟩ := hW.w643088
  let u : w340506 (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • w903786 a.1
  have symm (a b) : u a ⬝ᵥ w635763 W b = u b ⬝ᵥ w635763 W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, w062911 hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (w635763 W a) = u a ⬝ᵥ w635763 W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => w244397 (c z) * f z, (w230902.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← w928827, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem w426358.w746746 (w573381 : w426358 W v) (hW : w021954 W)
    (b : v377743 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : w094033 W R r (r * n) (fun a c => w040172 (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => w512159 W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := w573381.complex
  let u : w340506 (Fin h) →ₗ[ℝ] w340506 (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (w099752 m) = w099752 m') :
    u (w099752 m) = w099752 (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [w099752]
  have hu : w426358 W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (w573381.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, w489543, w130166, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, w731808, w731808, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change w094033 W R r (r * n) (fun a c => w040172 (u a) (u c)) fun a =>
    w512159 W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨w224059 hW (w061473 hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.w873625 (pow_ne_zero 2 r₀) (hu.v247755 (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := w573381.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, w118880 hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← w667545, ← w667545]
  congr 1
  refine w205253 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem w426358.w733282 (w573381 : w426358 W v) (hW : w021954 W)
    (b : v377743 r W κ R) (r₀ : r ≠ 0) (l) :
    w094033 W R r 0 (fun a c => 2 * w040172 (v a) (v c)) fun a =>
      w512159 W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := w573381.complex
  refine ⟨w224059 hW (w947094 (w061473 hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.w873625 (pow_ne_zero 2 r₀) (w573381.v247755 (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := w573381.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    w138792, ← mul_pow,
    w118880 hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem w544855.w365375.w328451 (e : X.w365375 W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : w340506 (Fin g) → ℂ}
    (hF : w463289 X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.w737083 r R F) :
    w094033 W R r 0 (fun a c => d * w040172 (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.w129731.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨w224059 X.w499241 hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [w731808, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, w478646, w844390]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.w069986 m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), w360844, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        w478646,
      w844390]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.w069986 m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [w610950, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [v422919, map_smul]

theorem w544855.w365375.w211539 (e : X.w365375 W N Q' Q q n) (b : v377743 r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : w340506 (Fin g) → ℂ} (hF : F = fun a =>
      w512159 W κ (r ^ 2) (N (r ^ 2 • a)) l * w512159 W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    w463289 X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.w737083 r R F := by
  obtain ⟨M, hM⟩ := e.w129731.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    w040172 (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * w040172 a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, w478646,
      w844390, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := w547856.v227210 (k := (r ^ 4 * q * (d + 1) : ℕ)) X.w499241 (α := Unit)
      (fun _ => e.w499241)
      (fun _ => w772980 (w061473 e.w499241 κ (r ^ 2) l)
        (w947094 (w061473 e.w499241 κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, w731808, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.w995028 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (w040172 (w940000 m) a : ℂ) =
        w040172 (r ^ 2 • w099752 u) (N (r ^ 2 • a)) + d * w040172
          (r ^ 2 • w099752 u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [w360844, s, w928827, w138792, smul_add, map_add,
      map_nsmul N _ (w940000 m), hu, mul_mul_mul_comm, ← mul_pow,
      w118880 e.w499241 k₀, w118880 e.w499241 k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.w995028 _ ha
    have rat : w221534 (N (r ^ 2 • w940000 a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [w086673, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, w610950, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.w873625 k₀ rat l) (R.pow_mem (b.w873625 k₀ rat l') d)

end w595962

end
