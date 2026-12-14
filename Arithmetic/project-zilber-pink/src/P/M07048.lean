import P.M63861
import P.M64728
import P.M03054
import P.M89269
import P.M99357
import P.M07810
import P.M20525

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w925767
open Matrix Module Complex w581521.L w581521.Top.U
open w851932 (w509195 w022064)
open w692049 (w793557)
variable {n : ℕ} {D : w063846} {x y : w295602 D.n ℝ} {U V : w508236 D.n} {a b : w295602 D.n ℂ}

theorem v237699 {R : Subring ℂ} {G : w427199 n ℤ} {e : ℂ} {w : w295602 n ℂ} (h : ∀ i, e * (G.map (Int.cast : ℤ → ℂ) *ᵥ w) i ∈ R) (i) :
    e * G.det * w i ∈ R := by
  have : G.adjugate.map (Int.castRingHom ℂ) *ᵥ G.map (Int.castRingHom ℂ) *ᵥ w = (G.det : ℂ) • w := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, ← RingHom.mapMatrix_apply, map_zsmul, map_one, smul_mulVec, one_mulVec,
      Int.cast_smul_eq_zsmul]
  rw [mul_assoc, show (G.det : ℂ) * w i = _ from (congrFun this i).symm, mulVec, dotProduct, Finset.mul_sum]
  exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem R _) (h j)
def w662836 {ν : AbsoluteValue ℂ ℝ} (w173738 : IsNonarchimedean ν) : Subring ℂ where
  carrier := {a | ν a ≤ 1}
  mul_mem' a b := (ν.map_mul _ _).trans_le (mul_le_one₀ a (ν.nonneg _) b)
  one_mem' := ν.map_one.le
  add_mem' a b := (w173738 _ _).trans (max_le a b)
  zero_mem' := ν.map_zero.trans_le zero_le_one
  neg_mem' a := (ν.map_neg _).trans_le a
theorem w993876 {p : ℕ} (v : w793557 p) {t : ℚ} (h : v.ν t ≤ 1) : t.den.Coprime p := ((Nat.Prime.coprime_iff_not_dvd v.hp.1).2 fun ⟨s, e⟩ => by
  have u := Top.w959494.v791575 v.w173738 v.hp.1 (w851932.v176317 v) (t := t.num) fun d => v.hp.1.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes t.reduced (Int.natCast_dvd.1 d) ⟨s, e⟩)
  rw [show (t.num : ℂ) = p * (s * t) by rw [← mul_assoc, ← Nat.cast_mul, ← e]; exact_mod_cast t.den_mul_eq_num.symm, map_mul] at u
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) ((w662836 v.w173738).mul_mem (natCast_mem (w662836 v.w173738) s) h)).trans_lt (w851932.v176317 v)).ne u).symm
theorem w739387 (a2 : w810138.F.w410957) {η : w427199 n ℚ} {H : w427199 n ℂ} (s : (minpoly ℚ η).Separable) (u : ∀ a ∈ w022064 η, ‖a‖ = 1) {p p' j : ℕ}
    (v : w793557 p) (v' : w793557 p') (h : ∀ a ∈ w022064 η, v.ν (p * a) ≤ 1) (h' : ∀ a ∈ w022064 η, v'.ν (p' * a) ≤ 1) {A : w427199 n ℤ}
    (hA : A.map (Int.cast : ℤ → ℂ) = ((p * p' : ℕ) : ℂ) ^ j • η.map (Rat.cast : ℚ → ℂ)) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, η.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) :
    ∃ E : ℤ, E ≠ 0 ∧ E.natAbs ≤ ((p * p' * 2) ^ n) ^ n ∧ ∀ i k, E * H i k ∈ w599178 (p * p') := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ∈ w022064 η := ⟨_, fun _ => ((minpoly ℚ η).rootSet_finite ℂ).mem_toFinset⟩
  have w908345 : T.card ≤ n := by
    rw [← Set.ncard_coe_finset, show (T : Set ℂ) = w022064 η from Set.ext hT]
    exact (Polynomial.ncard_rootSet_le _ ℂ).trans ((Polynomial.natDegree_le_of_dvd η.minpoly_dvd_charpoly
      η.charpoly_monic.ne_zero).trans_eq (η.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n)))
  have t : ∀ a ∈ T, a ∈ w599178 (p * p') := fun a m =>
    let ⟨z, z0, w⟩ := w889202.1 ((hT a).1 m); ⟨j, w182879 ⟨z, z0, by rw [hA, smul_mulVec, w, smul_smul]⟩⟩
  have l := w891608 s (fun a m => (hT a).2 (w889202.2 m)) t (fun i k => ⟨j, (congrArg (IsIntegral ℤ) (congrFun₂ hA i k)).mp
    (isIntegral_intCast _)⟩) (p * p') e
  have m : ∀ R : Subring ℂ, (∀ a ∈ T, ((p * p' : ℕ) : ℂ) * a ∈ R) → ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b)) ∈ R :=
    fun R h => prod_mem fun a m => prod_mem fun b m' => mul_sub (α := ℂ) _ a b ▸ sub_mem (h a m) (h b (Finset.mem_of_mem_erase m'))
  have q0 := mul_pos v.hp.1.pos v'.hp.1.pos
  obtain ⟨r, hr⟩ := w240050.w769822.w223935 a2 (c := ∏ a ∈ T, ∏ b ∈ T.erase a, (((p * p' : ℕ) : ℂ) * (a - b))) fun σ => by
    have w : ∀ a, a ∈ T ↔ σ a ∈ T := fun a => by
      rw [hT, hT]; exact ⟨w851932.v482624 σ, fun m => σ.symm_apply_apply a ▸ w851932.v482624 σ.symm m⟩
    simp only [map_prod]
    exact Finset.prod_equiv σ.toEquiv w fun a _ => Finset.prod_equiv σ.toEquiv (fun b => by simp [← w]) fun b _ => by simp
  have d := w011351 (hr ▸ m _ fun a b => mul_mem (natCast_mem _ _) (t a b)) (Nat.Coprime.mul_right
    (w993876 v (hr ▸ m (w662836 v.w173738) fun a b => by
      rw [Nat.cast_mul, mul_right_comm]; exact mul_mem (h a ((hT a).1 b)) (natCast_mem _ _)))
    (w993876 v' (hr ▸ m (w662836 v'.w173738) fun a b => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) (h' a ((hT a).1 b)))))
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hr
  refine ⟨r.num, Int.cast_ne_zero (α := ℂ).1 (hr ▸ Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b m =>
    mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') (sub_ne_zero.2 (Finset.ne_of_mem_erase m).symm)), ?_, hr ▸ l⟩
  have k : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (B : ℕ), 0 < B → S.card ≤ n → (∀ a ∈ S, ‖f a‖ ≤ B) → ‖∏ a ∈ S, f a‖ ≤ (B ^ n : ℕ) :=
    fun S f B b c g => by
      rw [norm_prod, Nat.cast_pow]
      refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.2 b) c)
      rw [← Finset.prod_const]
      gcongr with a m
      exact g a m
  have := k T _ _ (by positivity) w908345 fun a m => k (T.erase a) (fun b => ((p * p' : ℕ) : ℂ) * (a - b)) (p * p' * 2) (by positivity)
    (Finset.card_erase_le.trans w908345) fun b m' => by
      rw [norm_mul, norm_natCast, Nat.cast_mul (p * p')]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
        rw [u a ((hT a).1 m), u b ((hT b).1 (Finset.mem_of_mem_erase m'))]; norm_num)) (Nat.cast_nonneg _)
  rw [← hr, norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this

def v674267 (x : w295602 n ℝ) (σ : w509195) : w295602 n ℂ := σ ∘ (I • v337716 x)
theorem w186937 (σ : w509195) : ad D.L ℂ (v674267 x σ) = σ.toRingHom.mapMatrix (v926915 D.L (v337716 x)) := by
  rw [v926915, ← w758509]; exact (H.w543396.w600122 σ.toRingHom (I • v337716 x)).symm
theorem w321284 (h : x ∈ D.X) (σ : w509195) : ad D.L ℂ (v674267 x σ) * ad D.L ℂ (v674267 x σ) * ad D.L ℂ (v674267 x σ) = ad D.L ℂ (v674267 x σ) := by
  rw [w186937, ← map_mul, ← map_mul]; exact congrArg _ (w906345 (v286093.w409743 h))
theorem w575270 (h : x ∈ w398963 U) (σ : w509195) : v674267 x σ ∈ v015092 U := w101330.2 fun φ => w990276.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap ∘ₗ
  LinearMap.mulLeft ℚ I ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)
theorem w022444 {u} (h : u ∈ U) : w972854 ℂ u ∈ v015092 U := Submodule.subset_span ⟨u, h, rfl⟩
theorem w267521 (h : ∀ u ∈ U, ∀ v ∈ V, ad D.L ℚ u *ᵥ v = 0) (m : a ∈ v015092 U) (m' : b ∈ v015092 V) : ad D.L ℂ a *ᵥ b = 0 := by
  have k : ∀ {W : w508236 D.n} {a b}, (∀ v ∈ W, ad D.L ℂ a *ᵥ w972854 ℂ v = 0) → b ∈ v015092 W → ad D.L ℂ a *ᵥ b = 0 := fun {W a b} e c =>
    Submodule.span_le (p := LinearMap.ker (ad D.L ℂ a).mulVecLin).2 (Set.forall_mem_image.2 e) c
  refine k (fun v c => ?_) m'
  rw [w605519, k (fun u d => ?_) m, neg_zero]
  rw [w605519, w824640, w172034, h u d v c, neg_eq_zero]
  exact funext fun _ => Rat.cast_zero
theorem w067924 (h : ad D.L ℂ a *ᵥ b = 0) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  sub_eq_zero.1 ((w343292 a b).symm.trans (by rw [h, w611040]))
theorem w787352 : w825663 D.L ℂ = w246276 ℂ (w825663 D.L ℚ) := Matrix.ext fun i j => by simp [w825663, w246276]
theorem w820682 : w825663 D.L ℂ = (w825663 D.L ℤ).map Int.cast := Matrix.ext fun i j => by simp [w825663]
theorem w471608 {S : Set (w295602 D.n ℂ)} (h : ∀ u ∈ S, a ⬝ᵥ w825663 D.L ℂ *ᵥ u = 0) (m : b ∈ Submodule.span ℂ S) : a ⬝ᵥ w825663 D.L ℂ *ᵥ b = 0 :=
  (toBilin'_apply' _ _ _).symm.trans (Submodule.span_le (p := LinearMap.ker (toBilin' (w825663 D.L ℂ) a)).2
    (fun u c => (toBilin'_apply' _ _ _).trans (h u c)) m)
theorem w975267 {w} (h : ∀ u ∈ U, w ⬝ᵥ w825663 D.L ℚ *ᵥ u = 0) (m : b ∈ v015092 U) : w972854 ℂ w ⬝ᵥ w825663 D.L ℂ *ᵥ b = 0 :=
  w471608 (Set.forall_mem_image.2 fun u c => show _ ⬝ᵥ _ *ᵥ w972854 ℂ u = _ by
    rw [w787352, w172034, ← Rat.cast_zero, ← h u c]; simp [w972854, dotProduct]) m
theorem w608328 (h : D.w496948 U y) (m : b ∈ v015092 U) (o : ∀ a ∈ v015092 U, b ⬝ᵥ w825663 D.L ℂ *ᵥ a = 0) : b = 0 := funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (v286093.w458269 h (w101330.1 m φ) fun u c => by
    have := congrArg φ (o _ (w022444 c))
    rw [w787352, w172034, map_zero] at this
    simpa only [dotProduct, w972854, map_sum, mul_comm (b _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm _ (φ _),
      Function.comp_apply] using this) i
theorem w069532 (u : w295602 D.n ℤ) : ad D.L ℂ (w972854 ℂ (w684624 u)) = (ad D.L ℤ u).map Int.cast :=
  ((H.w543396.w600122 (Int.castRingHom ℂ) u).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))).symm
theorem w174784 (i : Fin n) : w972854 ℂ (w684624 (Pi.single i 1)) = Pi.single i 1 := funext fun j => by
  by_cases d : j = i <;> simp [w972854, w684624, d]
theorem w796576 {N : ℕ} {u u' : w295602 D.n ℤ} (h : ∀ z ∈ U, ((N : ℚ) • w684624 u - w684624 u') ⬝ᵥ w825663 D.L ℚ *ᵥ z = 0) (m : b ∈ v015092 U) :
    N * (w972854 ℂ (w684624 u) ⬝ᵥ w825663 D.L ℂ *ᵥ b) = w972854 ℂ (w684624 u') ⬝ᵥ w825663 D.L ℂ *ᵥ b := by
  have := w975267 h m
  rwa [show w972854 ℂ ((N : ℚ) • w684624 u - w684624 u') = (N : ℂ) • w972854 ℂ (w684624 u) - w972854 ℂ (w684624 u') from funext fun _ => by simp [w972854],
    sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
theorem w375192 (D : w063846) : (w825663 D.L ℤ).det ≠ 0 := fun z => w084195 (R := ℂ) D.mem (by rw [w820682, ← Int.cast_det, z, Int.cast_zero])

variable (c : D.w296332 x)
include c
theorem w942524 (m : a ∈ v015092 (D.v804134 x)) (m' : b ∈ v015092 (D.v804134 x)) : ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a :=
  w067924 (w267521 (fun u d v e => c.2.le (Submodule.subset_span ⟨u, d, v, e, rfl⟩)) m m')
theorem v080706 (σ : w509195) : v674267 x σ ∈ v015092 (D.v804134 x) := w575270 (w958473 c.1).2.2 σ
theorem w138120 : v015092 (D.v804134 x) ≤ Submodule.span ℂ (Set.range (v674267 x)) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (I • v337716 x))) := IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 fun i => (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).mul (H.w543396.w543519 c i))
  have : D.v804134 x ≤ D.v804134 x ⊓ ((Submodule.span ℂ (Set.range (v674267 x))).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) :=
    sInf_le ⟨fun u d v e => bot_le (α := w508236 D.n) (c.2.le (Submodule.subset_span ⟨u, d.1, v, e.1, rfl⟩)),
      w990276.2 fun φ => ⟨w990276.1 (w958473 c.1).2.2 φ, (congrArg (· ∈ Submodule.span ℂ (Set.range (v674267 x)))
        (funext fun i => by simp [v337716])).mp (v467982 (z := I • v337716 x) _ (ext' _)
          (fun i => IntermediateField.subset_adjoin ℚ (Set.range (I • v337716 x)) ⟨i, rfl⟩) (φ ∘ₗ imLm.restrictScalars ℚ))⟩⟩
  exact Submodule.span_le.2 (Set.forall_mem_image.2 fun u d => (this d).2)
theorem v072991 : ∃ s ≤ D.n, ∃ τ : Fin s → w509195, LinearIndependent ℂ (v674267 x ∘ τ) ∧ v015092 (D.v804134 x) ≤ Submodule.span ℂ (Set.range (v674267 x ∘ τ)) ∧
    ∀ b ∈ v015092 (D.v804134 x), (∀ i, v674267 x (τ i) ⬝ᵥ w825663 D.L ℂ *ᵥ b = 0) → b = 0 := by
  obtain ⟨f, f1, f2, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (v674267 x))
  choose τ hτ using f1
  obtain rfl : v674267 x ∘ τ = f := funext hτ
  have := (w138120 c).trans f2.ge
  exact ⟨_, (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ), τ, w207706, this, fun b m o => w608328 (w115923 (w958473 c.1)) m
    fun a d => w471608 (Set.forall_mem_range.2 fun i => (w198395 _ _).trans (o i)) (this d)⟩
theorem v376252 (σ τ : w509195) : ∃ t : ℤ, |t| ≤ D.n ∧ v674267 x σ ⬝ᵥ w825663 D.L ℂ *ᵥ v674267 x τ = t :=
  w891079 (v674267 x σ) (v674267 x τ) ▸ w216860 (w321284 c.1 σ) (w321284 c.1 τ) (w942524 c (v080706 c σ) (v080706 c τ))
theorem w679632 : (Set.range (v674267 x)).Finite ∧ (Set.range (v674267 x)).ncard ≤ (2 * D.n + 1) ^ D.n := by
  classical
  obtain ⟨s, l, τ, -, -, sp⟩ := v072991 c
  choose g g1 g2 using v376252 c
  have m : Set.MapsTo (fun w i => v674267 x (τ i) ⬝ᵥ w825663 D.L ℂ *ᵥ w) (Set.range (v674267 x))
      ((Fintype.piFinset fun _ : Fin s => Finset.Icc (-D.n : ℤ) D.n).image fun t i => (t i : ℂ)) := by
    rintro _ ⟨σ, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => g (τ i) σ, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (g1 _ _)),
      funext fun i => (g2 _ _).symm⟩)
  have i : Set.InjOn (fun w i => v674267 x (τ i) ⬝ᵥ w825663 D.L ℂ *ᵥ w) (Set.range (v674267 x)) := by
    rintro _ ⟨σ, rfl⟩ _ ⟨ρ, rfl⟩ e
    exact sub_eq_zero.1 (sp _ (sub_mem (v080706 c σ) (v080706 c ρ)) fun i => by
      rw [mulVec_sub, dotProduct_sub]; exact sub_eq_zero.2 (congrFun e i))
  refine ⟨(Finset.finite_toSet _).of_injOn m i, (Set.ncard_le_ncard_of_injOn _ m i).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans ?_))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) l)
variable {N : ℕ} (d : D.v699124 (D.v804134 x) N)
include d
theorem w133797 (σ : w509195) (i) : IsIntegral ℤ (N * (w825663 D.L ℤ).det * v674267 x σ i) :=
  v237699 (R := (integralClosure ℤ ℂ).toSubring) (fun j => by
    obtain ⟨u, u1, w780697⟩ := d.2 (Pi.single j 1)
    have := w796576 w780697 (v080706 c σ)
    rw [w174784, single_dotProduct, one_mul, w198395, w891079] at this
    rw [← w820682, this]
    exact w888166 (w321284 c.1 σ) (w942524 c (v080706 c σ) (w022444 u1)) fun a e => w182879 (w069532 u ▸ e)) i
theorem w859422 : w581013 {a | ∃ σ i, v674267 x σ i = a} ((2 * D.n).factorial * (N * (w825663 D.L ℤ).det).natAbs) := by
  refine ⟨mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 (mul_ne_zero (Nat.cast_ne_zero.2 d.1.ne') (w375192 D))), ?_⟩
  rintro l O σ p v e z _ ⟨ρ, i, rfl⟩
  obtain ⟨s, -, τ, -, -, sp⟩ := v072991 c
  refine congrFun (sub_eq_zero.1 (sp _ (sub_mem (v080706 c (ρ.trans σ)) (v080706 c ρ)) fun j => ?_)) i
  obtain ⟨t, t1, t2⟩ := v376252 c (τ j) (ρ.trans σ)
  obtain ⟨t', w368369, w740169⟩ := v376252 c (τ j) ρ
  have i := w133797 c d
  rw [← Int.cast_natCast, ← Int.cast_mul] at i
  generalize N * (w825663 D.L ℤ).det = m at *
  have k : v674267 x (τ j) ⬝ᵥ w825663 D.L ℂ *ᵥ (v674267 x (ρ.trans σ) - v674267 x ρ) = (t - t' : ℤ) := by
    rw [mulVec_sub, dotProduct_sub, t2, w740169, Int.cast_sub]
  have := v511997 O p v (t := m * (m * (t - t'))) (by
    rw [Int.cast_mul, Int.cast_mul, ← k, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul (m : ℂ) (v674267 x (τ j)), ← smul_dotProduct,
      ← mulVec_smul, dotProduct_mulVec]
    refine O.valuation.map_sum_lt one_ne_zero fun a _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (sum_mem fun b _ =>
      mul_mem (w082776 O (i _ b)) (intCast_mem O _)))).trans_lt ?_
    simpa [v674267, mul_sub] using w711549 e (i ρ a))
  have q := Nat.prime_iff_prime_int.1 p
  have z' : ¬ (l : ℤ) ∣ m := fun w => z ((Int.natCast_dvd.1 w).mul_left _)
  rw [k, Int.eq_zero_of_abs_lt_dvd ((q.dvd_or_dvd ((q.dvd_or_dvd this).resolve_left z')).resolve_left z') (by
    have := not_le.1 fun w => z ((p.dvd_factorial.2 w).mul_right _)
    have := abs_sub t t'
    omega), Int.cast_zero]
theorem den {q : ℕ} (co : N.Coprime q) {E : ℤ} (w465394 : E ≠ 0) (h : ∀ i j, E * v926915 D.L (v337716 x) i j ∈ w599178 q) :
    ∃ N' ≤ D.n.factorial * (D.n + 1) ^ D.n * (w825663 D.L ℤ).det.natAbs * E.natAbs ^ 2, D.v699124 (D.v804134 x) N' := by
  obtain ⟨s, l, τ, li, sp, w609610⟩ := v072991 c
  choose g g1 g2 using v376252 c
  have kw : ∀ σ u, E * (w972854 ℂ (w684624 u) ⬝ᵥ w825663 D.L ℂ *ᵥ v674267 x σ) ∈ w599178 q := fun σ u => by
    simp only [w891079, w069532, w186937, trace, diag_apply, mul_apply, Finset.mul_sum, mul_left_comm (E : ℂ)]
    exact sum_mem fun i _ => sum_mem fun j _ => mul_mem (intCast_mem _ _) (by simpa using w996471 σ (h j i))
  have ww := fun σ => v237699 (G := w825663 D.L ℤ) (w := v674267 x σ) fun j => by
    simpa only [w174784, single_dotProduct, one_mul, w820682] using kw σ (Pi.single j 1)
  have G : ∀ t i, ((of fun i j => g (τ i) (τ j)).map (Int.cast : ℤ → ℂ) *ᵥ t) i =
      v674267 x (τ i) ⬝ᵥ w825663 D.L ℂ *ᵥ ∑ j, t j • (v674267 x ∘ τ) j := fun t i => by
    simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, Function.comp_apply, g2, smul_eq_mul, mul_comm (t _)]
    rfl
  have w979360 : |(of fun i j => g (τ i) (τ j)).det| ≤ _ := det_le (abv := AbsoluteValue.abs) fun i j => g1 (τ i) (τ j)
  generalize (of fun i j => g (τ i) (τ j)) = Γ at G w979360
  have w400965 : Γ.det ≠ 0 := fun z => by
    obtain ⟨t, t0, e⟩ := (exists_mulVec_eq_zero_iff (M := Γ.map (Int.cast : ℤ → ℂ))).2 (by rw [← Int.cast_det, z, Int.cast_zero])
    exact t0 (funext (Fintype.linearIndependent_iff.1 li t (w609610 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (v080706 c _))
      fun i => (G t i).symm.trans (congrFun e i))))
  have w314287 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  refine ⟨(E * Γ.det * (E * (w825663 D.L ℤ).det)).natAbs, ?_, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero w465394 w400965) (mul_ne_zero w465394 (w375192 D))),
    fun u => ?_⟩
  · have : Γ.det.natAbs ≤ D.n.factorial * (D.n + 1) ^ D.n := le_trans (by
      rw [Fintype.card_fin, ← Int.natCast_natAbs, nsmul_eq_mul] at w979360; exact_mod_cast w979360) (Nat.mul_le_mul (Nat.factorial_le l)
        ((Nat.pow_le_pow_left D.n.le_succ s).trans (Nat.pow_le_pow_right D.n.succ_pos l)))
    simp only [Int.natAbs_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  obtain ⟨u', u1, w780697⟩ := d.2 u
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp (w022444 ((D.v804134 x).smul_mem (N : ℚ)⁻¹ u1)))
  have t1 := v237699 (R := w599178 q) (G := Γ) (e := E) (w := t) fun i => by
    rw [G, e, w198395, show w972854 ℂ ((N : ℚ)⁻¹ • w684624 u') = (N : ℂ)⁻¹ • w972854 ℂ (w684624 u') from funext fun _ => by simp [w972854], smul_dotProduct,
      ← w796576 w780697 (v080706 c _), smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d.1.ne')]
    exact kw _ u
  have t2 : ∀ i, ((E * Γ.det * (E * (w825663 D.L ℤ).det) : ℤ) : ℂ) * w972854 ℂ ((N : ℚ)⁻¹ • w684624 u') i ∈ w599178 q := fun i => by
    rw [← e, Finset.sum_apply, Finset.mul_sum]
    exact sum_mem fun j _ => by
      convert mul_mem (t1 j) (ww (τ j) i) using 1
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]; push_cast; ring
  generalize E * Γ.det * (E * (w825663 D.L ℤ).det) = m at t2
  have w823203 : w684624 (fun i => (((m.natAbs : ℚ) • (N : ℚ)⁻¹ • w684624 u') i).num) = (m.natAbs : ℚ) • (N : ℚ)⁻¹ • w684624 u' := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (w011351 (q := q) (by
      rw [Nat.cast_natAbs]
      rcases abs_choice m with w | w <;> rw [w]
      · simpa [w972854] using t2 i
      · simpa [w972854] using t2 i) (co.coprime_dvd_left (v745907 (by
        convert isIntegral_intCast (R := ℤ) (B := ℂ) (m.natAbs * u' i) using 1
        have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
        simp only [w684624, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv, Rat.cast_intCast, Int.cast_mul,
          Int.cast_natCast]
        field_simp))))
  refine ⟨_, w823203 ▸ (D.v804134 x).smul_mem _ ((D.v804134 x).smul_mem _ u1), fun z w => ?_⟩
  rw [w823203, ← smul_sub, ← inv_smul_smul₀ w314287 (w684624 u), ← smul_sub, smul_dotProduct, smul_dotProduct, w780697 z w, smul_zero, smul_zero]
end w581521.w925767
