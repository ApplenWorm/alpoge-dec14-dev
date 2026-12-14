import P.M86769
import P.M70462
import P.M89270
import P.M59870
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
local instance (priority := 500) w399838.w930260.w859288 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.w221971 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.w221971 (n w187536)) w324884 := w689790
local instance w399838.w930260.w050460 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.w221971 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.w221971 n)) w324884 := w689790
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G.I
open Matrix w581521.L w581521.w926680 w581521.w926680.U Filter Topology
open W (w997872 w225675 v699051)
open NormedSpace (exp)
open N.w931005 (w374330 v401834 w790841)
open scoped N.w931005
open Complex hiding exp
open P (w350410 w611667)
open B (w830823 w529675 w029762 w450672)
variable {D : w063846} {T : ℝ} {x : w295602 D.n ℝ} {P : w473129 D.n} {F F' : w427199 D.n ℝ}
theorem w873034 (z : w017897) (n ν j : ℕ) : w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 ν).v873474 (w399838.w930260.w943200 j))) (w399838.w930260.v836415 10) w399838.w930260.w943200 fun (c : ℕ) => ∀ (D : w063846) (T N m : ℕ) x P (u : Fin m → w295602 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → w676976 D x P T → (∀ i, w770535 D x (w283547 (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ w732326 (W.map (Int.castRingHom ℝ) * w687699 (Fin N) (w656176 ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × w295602 D.n ℤ, W * w284578 D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × w295602 D.n ℤ, w ᵥ* (w284578 D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := w314527 z ν
  refine ⟨(n + (j + 1 + 1 + w221971 n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := w130284 s.1
  obtain ⟨d, W, w247127, w187560, w850106, w392929, w705478⟩ := z _ _ (fun e : Fin m × Fin D.n => w687699 (Fin N) P⁻¹.1 *
      (w284578 D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * w687699 (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + w221971 n) + 1 + 1)) l'' fun e I J => by
    have k := w052607 t (w564210 x _ ▸ q e.1) (s.v122109 e.2) (C.w374192 _)
    have w456038 := w517516 (κ := Fin N) (X := w656176 ℝ P⁻¹ * (ad D.L ℝ ⁅w283547 (u e.1), w007793 P e.2⁆ * w656176 ℝ P)) (fun a b => w085426 t (by
      rw [w536605, ← mulVec_mulVec, ← w160612]
      exact s.w074208 l ((C.v840495 _ _).trans (w052607 t ((C.v840495 _ _).trans k) (s.v122109 b) (C.w374192 _))) a) le_rfl) I J
    replace w456038 := w456038.trans (w052607 t (w548571 ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have w475049 := (mul_le_of_le_one_right (abs_nonneg _) (w767342 I J)).trans (w085426 t (j := n + (j + 1 + 1 + w221971 n) + 1) ((C.w433707 _ _).trans k)
      (by omega))
    have r : ∀ v : w295602 D.n ℤ, Int.castRingHom ℝ ∘ v = w283547 v := fun v => funext fun i => (w660928 v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, w433610, w433610, w490366, r, r, ← w011331, w284578, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← w236454 (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (w619373 P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (w569985 ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (w533347 t ((abs_add_le _ _).trans (w533347 t w456038 w456038)) ((abs_mul _ _).trans_le w475049))
  have w674330 : w687699 (Fin N) P.1 * w687699 (Fin N) P⁻¹.1 = 1 := by rw [← w557286, P.mul_inv, w567117]
  refine ⟨d, W * w687699 (Fin N) P⁻¹.1, w247127, fun a b => ?_, fun e => ?_, w376731 w392929 _, fun w k => ?_⟩
  · rw [Matrix.map_mul, w433610, Matrix.mul_assoc, show _ * w687699 (Fin N) (w656176 ℝ P) = 1 from w569985 ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (w533347 t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast w187560 a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * w687699 (Fin N) P⁻¹.1) (w850106 (e.1, i))
    simp only [Matrix.mul_assoc, w674330, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, w573381⟩ := w705478 (w ᵥ* w687699 (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, w433610, vecMul_vecMul, ← mul_assoc, w569985, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, w433610, ← vecMul_vecMul, ← w573381, vecMul_vecMul, w569985, vecMul_one]⟩
theorem w501066 (nu : w386569) (n ν c : ℕ) : w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 ν).v873474 (w399838.w930260.w943200 c))) (w399838.w930260.v836415 9) w399838.w930260.w943200 fun (a : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 ν).v873474 (w399838.w930260.w943200 c))) (w399838.w930260.v836415 9) w399838.w930260.w943200 fun (e : ℕ) => ∀ (D : w063846) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → w676976 D x P T → w732326 (W * w687699 (Fin N) (w656176 ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : w427199 D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : w427199 d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → w732326 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → w379299 D p → w379299 D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * w687699 (Fin N) p * w687699 (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * w687699 (Fin N) k * w687699 (Fin N) F * L) ofRealHom) →
      j ^ 2 * w926680.w687699 D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ w732326 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have w602661 : ∀ i, w399838.w930260.w588642 (w399838.w930260.w943200 (ν + (ν + c + i * n))) (w399838.w930260.w943200 (b i)) 0 := fun i => w399838.w930260.w588642.eq (congrFun hb i)
  refine ⟨ν + b (w221971 n) + b (w221971 n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + w221971 n),
    fun D T x P N d W l l1 w079641 w166225 d0 s w Z F p k L R ℓ σ j G y m hF hL w702372 w400965 w118748 w460362 rk w568829 hR w174531 e1 e2 w694113 => ?_⟩
  have t := s.2.1
  have w375114 : ∀ g (u : ℝ) i, w379299 D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (w833574 P j) (w833574 P j) ≤ u ^ i) →
      w732326 (W * w687699 (Fin N) g * w687699 (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have w780697 := t.trans v
    have := w108574 w780697 w079641 (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (w093279 w780697 l1 (A := w656176 ℝ P⁻¹ * (g * F))
      fun a b => w085426 w780697 (by
        rw [w536605, ← mulVec_mulVec]
        exact (w074208 (r.2 y m) _ a).trans (by rw [w187285 r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← w557286, ← mul_assoc, (w619373 P).1, one_mul, w557286, ← Matrix.mul_assoc] at this
    exact hb ▸ w108574 w780697 w079641 this hL w702372
  have w456038 := w663414 d0 Z w174531 hR (w375114 k T _ rk le_rfl (w568829 ▸ (s.v757872 l).2)) e2
  have w475049 := mul_le_mul_of_nonneg_left (w052607 t (w052607 t (w052607 t (w548571 w079641 t) (le_refl (T ^ b (w221971 n))) (by positivity))
    (le_refl (T ^ b (w221971 n))) (by positivity)) (w548571 (Nat.factorial_le w166225) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace w475049 := (w456038.trans_eq (by ring)).trans w475049
  obtain ⟨w575353, r1, -, r2, -⟩ := nu D l _ (w460362.2 y m) x s.1
  have q0 : 0 ≤ v974390 D x (p *ᵥ y) := (w564210 _ _).ge.trans' ((w130284 s.1).w374192 _)
  have a1 : 1 ≤ T ^ (ν + b (w221971 n) + b (w221971 n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (w221971 n) + b (w221971 n) + ν.factorial) = A, w926680.w687699 D (p *ᵥ y) x = ρ, v974390 D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hu
  have w303567 : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, w694113]; field_simp
  have w824431 : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right w575353.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have w353047 : T ≤ u * ρ := w303567 ▸ le_mul_of_one_le_right (by linarith) w475049
  have v := w353047.trans w824431
  have w780697 := t.trans v
  have w629055 : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have w839076 : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) w575353
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at w839076
  have w670006 := w533347 w780697 (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (w085426 w780697 ((Real.sq_sqrt q0).trans_le (w839076.trans
    (w052607 w780697 (w548571 le_rfl w780697) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos w118748]
  refine (mul_le_mul_of_nonneg_left (w375114 p u _ w460362 v (fun j => (w564210 _ _).ge.trans ((r2 _).trans (w052607 w780697 ((pow_le_pow_left₀
    (by positivity) w670006 _).trans_eq (pow_mul _ _ _).symm) ((w564210 _ _).trans_le (((s.v757872 l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((w564210 _ _).ge.trans' ((w130284 s.1).w374192 _))))) a i) w118748.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact w052607 w780697 le_rfl ((le_abs_self _).trans (w085426 w780697 w629055 le_rfl)) (by positivity)
end w581521.w964983.G.I
