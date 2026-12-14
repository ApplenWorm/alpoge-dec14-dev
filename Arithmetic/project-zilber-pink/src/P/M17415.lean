import P.M70898
import P.M64728
import P.M15518

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix Complex w581521.Lie w581521.L w581521.Top w581521.Top.U
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {ι : Type} [Fintype ι] [DecidableEq ι] {x y : w295602 n ℂ}

theorem w749342 {Q A B : w427199 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)
theorem w372124 (c : ad L ℝ J ^ 3 = -ad L ℝ J) (β : LinearMap.BilinForm ℝ (w295602 n ℝ)) (s : ∀ u v, β u v = β v u)
    (i : ∀ x u v, β (ad L ℝ x *ᵥ u) v = -β u (ad L ℝ x *ᵥ v)) (p : ∀ u ≠ 0, 0 < -β u (w178655 L J *ᵥ u))
    (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ w715738 L := by
  obtain ⟨B, rfl⟩ := toBilin'.surjective β
  simp only [toBilin'_apply'] at s i p
  have a : ∀ x, (ad L ℝ x)ᵀ * B = -(B * ad L ℝ x) := fun x => w307637 fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, i, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  have k : ∀ B : w427199 n ℝ, Bᵀ = B → (ad L ℝ J)ᵀ * B = -(B * ad L ℝ J) → (-(B * w178655 L J)).IsHermitian := fun B s a => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, s, w178655, two_smul, pow_two]
    simp only [transpose_add, transpose_mul, transpose_one]
    linear_combination (norm := noncomm_ring) a * ad L ℝ J + a * ad L ℝ J - (ad L ℝ J)ᵀ * a - (ad L ℝ J)ᵀ * a
  have q : (-(B * w178655 L J)).PosDef := .of_dotProduct_mulVec_pos (k B (w307637 fun u v => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, s]) (a J)) fun u d => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]; exact p u d
  refine ⟨c, .of_dotProduct_mulVec_pos (k _ w804354 (w003932 J)) fun u d => ?_⟩
  rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w891079, neg_pos]
  refine w749342 (B := ad L ℝ (w178655 L J *ᵥ u)) q ?_ (mt (z u) d)
  rw [mul_neg, ← mul_assoc, a, neg_mul, neg_mul, mul_assoc, mul_assoc, w582246 c, mulVec_mulVec, w310680 c, one_mulVec]

namespace v208099
variable (R : v208099 L J E ι) (σ : ℂ ≃+* ℂ)
def v132842 : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ := Fintype.linearCombination ℂ fun k => (R.ρ (Pi.single k 1)).map σ
theorem w577540 (x) : R.v132842 σ x = (R.ρ (σ.symm ∘ x)).map σ := by
  simp only [w433610 R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]; rfl
theorem w265721 (x y) : R.v132842 σ (ad L ℂ x *ᵥ y) = R.v132842 σ x * R.v132842 σ y - R.v132842 σ y * R.v132842 σ x := by
  simp only [w577540, w059512, R.lie, Matrix.map_sub _ (map_sub σ), Matrix.map_mul]
theorem w766991 (K : w032377 E) (z : ∀ t, R.v132842 (K.s t) x = 0) : x = 0 := R.inj x fun σ => Matrix.ext fun p q => by
  obtain ⟨t, a⟩ := K.w511153 σ.symm
  have : R.v132842 σ.symm = R.v132842 (K.s t) := by
    rw [v132842, v132842]; congr; ext k p q; exact a _ (R.w536605 k p q)
  exact σ.symm.map_eq_zero_iff.1 (congrFun₂ ((R.w577540 σ.symm x).symm.trans ((LinearMap.congr_fun this x).trans (z t))) p q)
theorem v940888 (x p q) : R.h p * R.ρ (star x) p q = -star (R.ρ x q p) * R.h q := by
  have := congrFun₂ (R.w313531 x) p q
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.zero_apply] at this
  linear_combination this
theorem w810213 (cm : w296332 E) (u : w295602 n ℝ) (p q) : σ (R.h p) * R.v132842 σ (v337716 u) p q = -star (R.v132842 σ (v337716 u) q p) * σ (R.h q) := by
  have a := fun k => congrArg σ (R.v940888 (Pi.single k 1) p q)
  simp only [Pi.star_single, star_one, map_mul, map_neg, (cm.2.2 σ _ (R.w536605 _ _ _)).2] at a
  simp only [v132842, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, show ∀ k, star (v337716 u k) = v337716 u k from congrFun (w503331 u)]
  exact Finset.sum_congr rfl fun k _ => by linear_combination v337716 u k * a k
variable {σ} in
theorem v505063 {d : ι → ℂ} (a : (2 : ℂ) • (R.ρ (σ.symm ∘ v337716 J)).map σ = diagonal d) : R.v132842 σ (v337716 J) = diagonal (fun p => d p / 2) ∧
    R.ρ (σ.symm ∘ v337716 J) = diagonal fun p => σ.symm (d p / 2) := by
  have : (R.ρ (σ.symm ∘ v337716 J)).map σ = diagonal fun p => d p / 2 := by
    rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (Matrix.map _ _), a, ← diagonal_smul]
    exact congrArg _ (funext fun p => (div_eq_inv_mul _ _).symm)
  exact ⟨(R.w577540 σ _).trans this, by
    rw [← diagonal_map (map_zero σ.symm), ← this]; exact Matrix.ext fun p q => (σ.symm_apply_apply _).symm⟩
theorem v750528 (p) : R.h p ≠ 0 := fun z => by
  obtain ⟨_, _, _, -, a, -⟩ := R.w375690 (RingEquiv.refl ℂ)
  simpa [z] using (a p).2
include R in
theorem v749107 (cm : w296332 E) (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ w715738 L := by
  have := cm.1
  obtain ⟨K⟩ := w596096 E
  choose a η ε _ b c using fun t => R.w375690 (K.s t)
  obtain ⟨T, hT⟩ : ∃ T : Fin K.d → w295602 n ℝ →ₗ[ℝ] Matrix ι ι ℂ, ∀ t u, T t u = R.v132842 (K.s t) (v337716 u) :=
    ⟨fun t => (R.v132842 (K.s t)).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _, fun _ _ => rfl⟩
  have l : ∀ t u v, T t (ad L ℝ u *ᵥ v) = T t u * T t v - T t v * T t u := fun t u v => by
    rw [hT, hT, hT, w801708, ← w108612, w265721]
  have j : ∀ t u p q, T t (ad L ℝ J *ᵥ u) p q = I * (ε t p - ε t q) / 2 * T t u p q := fun t u p q => by
    rw [l, hT t J, (R.v505063 (c t)).1, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  have i : ∀ u, (∀ t, T t u = 0) → u = 0 := fun u k => funext fun l =>
    ofReal_eq_zero.1 (congrFun (R.w766991 K fun t => (hT t u).symm.trans (k t)) l)
  have s : ∀ t p, (ε t p : ℂ) ^ 2 = 1 := fun t p => by rcases (b t p).1 with q | q <;> simp [q]
  refine w372124 (ext_iff_mulVec.2 fun u => sub_eq_zero.1 (i _ fun t => Matrix.ext fun p q => ?_))
    (∑ t, ((LinearMap.mul ℝ _).compl₁₂ (T t) (T t)).compr₂ (reLm ∘ₗ traceLinearMap ι ℝ ℂ)) ?_ ?_ (fun u d => ?_) z
  · simp only [pow_three, ← mulVec_mulVec, neg_mulVec, sub_neg_eq_add, map_add, Matrix.add_apply, j, Matrix.zero_apply]
    linear_combination T t u p q * I * ((ε t p - ε t q : ℂ) ^ 3 * I_mul_I - (ε t p - 3 * ε t q : ℂ) * s t p +
      (ε t q - 3 * ε t p : ℂ) * s t q) / 8
  all_goals simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, traceLinearMap_apply, reLm_coe, ← Finset.sum_neg_distrib]
  · exact fun u v => Finset.sum_congr rfl fun t _ => by rw [trace_mul_comm]
  · exact fun w u v => Finset.sum_congr rfl fun t _ => by
      rw [l, l, ← neg_re, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
  have k := fun t => w819771 (X := T t u) (Y := T t (w178655 L J *ᵥ u)) (fun p => (b t p).2) fun p q => by
    have w := R.w810213 (K.s t) cm u p q
    have v : ∀ p, ((K.s t (R.h p)).re : ℂ) = K.s t (R.h p) := fun p =>
      conj_eq_iff_re.1 ((cm.2.2 _ _ (R.hm p).1).2.symm.trans (congrArg _ (R.hm p).2))
    simp only [w178655, two_smul, pow_two, add_mulVec, one_mulVec, ← mulVec_mulVec, map_add, Matrix.add_apply, j, ofReal_mul, v]
    rw [← hT] at w
    linear_combination η t * ε t q * w + η t * K.s t (R.h p) * T t u p q * (ε t p * (ε t p - ε t q : ℂ) ^ 2 * I_mul_I -
      (ε t p - 2 * ε t q : ℂ) * s t p - ε t p * s t q) / 2
  obtain ⟨t, m⟩ := not_forall.1 (mt (i u) d)
  exact Finset.sum_pos' (fun t _ => (k t).1) ⟨t, Finset.mem_univ t, (k t).2 m⟩

def w662836 : Submodule ℂ (w295602 n ℂ) where
  carrier := {x | ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, star a = a → σ a = a) ∨ R.ρ (σ ∘ x) = 0}
  add_mem' {x y} a b σ := (a σ).elim .inl fun u => (b σ).imp_right fun v => by
    rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _, map_add, u, v, add_zero]
  zero_mem' σ := .inr (by rw [v356608, map_zero])
  smul_mem' c x a σ := (a σ).imp_right fun u => by rw [w287225, map_smul, u, smul_zero]
variable {R}
theorem w501978 (a : x ∈ R.w662836) (y) : ad L ℂ y *ᵥ x ∈ R.w662836 := fun σ => (a σ).imp_right fun u => by
  rw [w059512, R.lie, u, mul_zero, zero_mul, sub_zero]
theorem w334921 (a : x ∈ R.w662836) : star x ∈ R.w662836 := fun σ => (a (starRingAut.trans σ)).imp_left fun u b m s =>
  (congrArg σ s).symm.trans (u b m s)
theorem w382983 (cm : w296332 E) (a : x ∈ R.w662836) (b : y ∈ R.w662836) (e : R.ρ x = R.ρ y) : x = y := by
  have k : ∀ (σ : ℂ ≃+* ℂ) w, (∀ a ∈ E, σ a = a) → R.ρ w = 0 → R.ρ (σ ∘ w) = 0 := fun σ w f z => by
    rw [← Matrix.map_zero σ (map_zero σ), ← z, w433610, w208015]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (Matrix.ext fun p q => (f _ (R.w536605 k p q)).symm)
  have s := fun a m => (cm.2.2 starRingAut a m).1
  rw [← sub_eq_zero, ← map_sub] at e
  refine sub_eq_zero.1 (R.inj _ fun σ => (sub_mem a b σ).elim (fun f => (w768470 s f).elim (fun f => k σ _ f e) fun f => ?_) id)
  refine (congrArg R.ρ (funext fun _ => congrArg σ (star_star _).symm)).trans (k (starRingAut.trans σ) (star (x - y))
    (fun a m => (f _ (s a m)).trans (star_star a)) (Matrix.ext fun p q => mul_left_cancel₀ (R.v750528 p) ?_))
  rw [R.v940888, e]; simp
theorem w352511 (cm : w296332 E) (a : x ∈ R.w662836) (m : ∀ k, x k ∈ E) : σ ∘ x = x ∨ σ ∘ x = star x ∨ R.ρ (σ ∘ x) = 0 :=
  or_assoc.1 ((a σ).imp_left fun f => (w768470 (fun a m => (cm.2.2 starRingAut a m).1) f).imp (fun f => funext fun k => f _ (m k))
    fun f => funext fun k => f _ (m k))
end v208099
open w581521.LT.M.v208099

theorem w699179 (a : ∀ k, x k ∈ E) (b : ∀ k, y k ∈ E) (i) : (ad L ℂ x *ᵥ y) i ∈ E :=
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun l _ => mul_mem (by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (a k) (intCast_mem E _)) (b l)
theorem w127367 : w661643 (CartanMatrix.A r) := ⟨fun i => by simp [CartanMatrix.A], fun i j d => by
  simp only [CartanMatrix.A, of_apply, if_neg d]; split_ifs <;> omega, ⟨1, fun _ => one_pos, by simpa using w722946⟩, w093579⟩
theorem v208099.w524655 (R : v208099 L J E (Fin (r + 1))) (cm : w296332 E) (w575353 : 0 < r)
    (w020667 : ∀ p q, p ≠ q → ∃ x : w295602 n ℂ, (∀ k, x k ∈ E) ∧ R.ρ x = single p q 1 ∧ x ∈ R.w662836)
    (w395834 : ∀ W : Submodule ℂ (w295602 n ℂ), (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ R.w662836, σ ∘ x ∈ W) → ∀ x, x ∈ W) :
    ∃ P : w290982 L J E (CartanMatrix.A r) ⊤, P.v359527 ∧ ∀ i, R.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R.w662836 := by
  choose e e1 e2 w694113 using fun i : Fin r => w020667 _ _ i.castSucc_lt_succ.ne
  choose f f1 f2 w207706 using fun i : Fin r => w020667 _ _ i.castSucc_lt_succ.ne'
  choose a η ε _ b c using R.w375690
  have : ∀ σ (i : Fin r), ∃ m : ℤ, (ε σ i.castSucc - ε σ i.succ : ℂ) = 2 * m := fun σ i => by
    rcases (b σ i.castSucc).1 with u | u <;> rcases (b σ i.succ).1 with v | v <;> rw [u, v]
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
  choose μ hμ using this
  have h : ∀ i, R.ρ (ad L ℂ (e i) *ᵥ f i) = _ := fun i => by rw [R.lie, e2, f2, w666811]
  have s : ∀ i, star (e i) = (-R.h i.castSucc / R.h i.succ) • f i := fun i => w382983 cm (w334921 (w694113 i)) (R.w662836.smul_mem _ (w207706 i))
    (Matrix.ext fun p q => mul_left_cancel₀ (R.v750528 p) (by
      rw [R.v940888, map_smul, e2, f2, Matrix.smul_apply, single_apply, single_apply, if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, smul_eq_mul, mul_one, mul_div_cancel₀ _ (R.v750528 _), star_one, neg_one_mul]
      · simp))
  have z : ∀ {w y}, R.ρ w = 0 → y ∈ R.w662836 → ad L ℂ w *ᵥ y = 0 := fun u v =>
    w382983 cm (w501978 v _) (zero_mem _) (by rw [R.lie, u, mul_zero, zero_mul, sub_zero, map_zero])
  refine ⟨⟨e, f, _, μ, ⟨w127367, w575353⟩, fun i => ⟨fun q => ?_, fun k => ⟨e1 i k, f1 i k⟩, s i⟩, fun i j => ⟨w382983 cm (w501978 (w694113 i) _)
    (zsmul_mem (w694113 i) _) ?_, fun d => w382983 cm (w501978 (w207706 j) _) (zero_mem _) ?_⟩, fun σ i => ?_, fun σ i j =>
    w382983 cm (w501978 (w501978 (w207706 j) _) _) (zero_mem _) ?_, ⟨⟨fun _ _ _ _ => w395428.2 fun _ => trivial, fun _ _ =>
    w395428.2 fun _ => trivial⟩, fun W ⟨w, w'⟩ x _ => w395834 W (fun σ x m => ?_) x⟩, fun W w w' σ i j => ?_⟩, fun σ =>
    or_iff_not_imp_left.2 fun q i j => ⟨z ((w694113 i σ).resolve_left q) (w694113 j), z ((w694113 i σ).resolve_left q) (w207706 j)⟩,
    fun i => ⟨e2 i, w694113 i⟩⟩
  · simpa [q] using congrFun₂ (e2 i) i.castSucc i.succ
  · rw [w059037, w059037, R.lie, h, map_zsmul, e2, w786513, ← Int.cast_sub, w691516, Int.cast_smul_eq_zsmul]
  · rw [w059037, R.lie, e2, f2, single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective _).ne d),
      single_mul_single_of_ne _ _ _ _ ((Fin.castSucc_injective _).ne d.symm), sub_zero, map_zero]
  · have := w382983 cm (w501978 (w694113 i) (σ.symm ∘ v337716 J)) (R.w662836.smul_mem (σ.symm (I * μ σ i)) (w694113 i)) (by
      rw [R.lie, (R.v505063 (c σ)).2, map_smul, e2, w786513, ← map_sub]
      congr 2; linear_combination I / 2 * hμ σ i)
    simpa only [w059512, w445960, w287225, RingEquiv.apply_symm_apply, w059037] using congrArg (σ ∘ ·) this
  · rw [w059037, w059037, w059037, R.lie, h, map_zero]
    ext p q
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm, ← sub_mul, Matrix.zero_apply]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => ?_)
    replace d : p ≠ q := fun u => d (by rw [u, sub_self])
    rcases w352511 σ cm (w501978 (w207706 i) (e i)) (w699179 (e1 i) (f1 i)) with u | u | u
    · rw [u, h, diagonal_apply_ne _ d]
    · exact mul_left_cancel₀ (R.v750528 p) (by rw [u, R.v940888, h, diagonal_apply_ne _ d.symm, star_zero, neg_zero, zero_mul, mul_zero])
    · rw [u, Matrix.zero_apply]
  · let V : Submodule ℂ (w295602 n ℂ) := ⟨⟨⟨{x | σ ∘ x ∈ W}, fun u v => (congrArg (· ∈ W) (funext fun _ => map_add σ _ _)).mpr
      (add_mem u v)⟩, (congrArg (· ∈ W) (v356608 σ)).mpr (zero_mem W)⟩, fun c x u => (congrArg (· ∈ W) (w287225 σ x c)).mpr (W.smul_mem _ u)⟩
    obtain ⟨y, u, v⟩ := w237233 ((V ⊓ R.w662836).map R.ρ) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, ⟨(congrArg (· ∈ W) (w059512 σ x y)).mpr (w _ u.1 _ v.1), w501978 v.2 x⟩, R.lie x y⟩) (fun i => ⟨⟨_, ⟨w' σ i, w694113 i⟩, e2 i⟩,
      _, ⟨(V.smul_mem_iff (div_ne_zero (neg_ne_zero.2 (R.v750528 _)) (R.v750528 _))).1 ((congrArg (· ∈ V) (s i)).mp
        (w' (starRingAut.trans σ) i)), w207706 i⟩, f2 i⟩) (R.tr x)
    exact w382983 cm u.2 m v ▸ u.1
  · rcases w352511 σ cm (w694113 i) (e1 i) with u | u | u
    exacts [u.symm ▸ w _ (w' i).1 _ (w' j).1, (u.trans (s i)).symm ▸ w _ (W.smul_mem _ (w' i).2) _ (w' j).1,
      (congrArg (· ∈ W) (z u (w694113 j))).mpr (zero_mem W)]

theorem v208099.v003468 (R : v208099 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : Nonempty (v208099 L J E τ) := by
  obtain ⟨Φ, a, b, c⟩ := w427422 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.w536605 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩⟩
  · have := congrArg Φ (R.w313531 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.w375690 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem v208099.w592866 {D : w063846} (R : v208099 D.L D.y₀ E (Fin (r + 1))) (cm : w296332 E) (w575353 : 0 < r) (z : D.y₀ ≠ 0) :
    ∃ (D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), w925012 D D' α 0 ∧ D'.y₀ = w343542 α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
      ∃ P : w290982 D'.L D'.y₀ E (CartanMatrix.A r) ⊤, (P.v359527 ∧ ∃ σ, P.μ σ ≠ 0) ∧ ∃ R' : v208099 D'.L D'.y₀ E (Fin (r + 1)),
        R'.h = R.h ∧ (∀ x, R'.ρ (w246276 ℂ α *ᵥ x) = R.ρ x) ∧ (∀ N ∈ M.w592866 E R.h, ∃ x, R'.ρ (w972854 ℂ x) = N) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.w662836 := by
  have := cm.1
  obtain ⟨K⟩ := w596096 E
  obtain ⟨n, L, e, he⟩ := w502884 (M.w592866 E R.h)
  have v1 : ∀ {n} (k : Fin n), w972854 ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [w972854, Pi.single_apply, apply_ite]
  let g : w295602 D.n ℚ →ₗ[ℚ] M.w592866 E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.w592866 E R.h).toSubmodule fun x => show R.ρ (w972854 ℂ x) ∈ M.w592866 E R.h from ⟨fun p q => by
      rw [w208015, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.w536605 k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.w313531 (w972854 ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (w972854 ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have w168457 : w949582 D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← w172034, ← w824640, R.lie, Ring.lie_def]
  have k : ∀ x, w980156 e (w246276 ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [w208015 R.ρ]
    refine (w208015 (w980156 e ∘ₗ (w246276 ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, w172034, a]
    exact (w162223 e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : v337716 (w343542 α *ᵥ D.y₀) = w246276 ℂ α *ᵥ v337716 D.y₀ := (w801708 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : v208099 L (w343542 α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨w980156 e, R.h, w357368 _ fun i j => by
      have := w162223 e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, w474876, Rat.cast_intCast])),
    fun x => (w161236 e x).1, fun l p q => by
      rw [w980156, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (w161236 e x).2,
    w988363 e K, fun σ => by rw [j, v458770, k]; exact R.w375690 σ⟩
  have s := fun M => w325723 e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.v750528 (M := M)
  have w020667 : ∀ p q, p ≠ q → ∃ x : w295602 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.w662836 := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.v749107 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (v337716 x) fun σ => w443571 (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := w020667 p q d
    rw [← b, ← R'.lie, ← w445960 σ w, ← w059512, w108612, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, v356608, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.w524655 cm w575353 w020667 fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.w630281 ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨⟨n, L, _, pt⟩, α, w894284 w764984 w168457 i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), rfl, i, P,
    ⟨hP.1, w653426 P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (v337716 D.y₀) fun σ => ?_) l))⟩, R', rfl, k,
    fun M m => ⟨e ⟨M, m⟩, (w162223 e _).trans (congrArg _ (e.symm_apply_apply _))⟩, hP.2⟩
  rw [← k, ← v458770, ← j, u, show v337716 (0 : w295602 n ℝ) = 0 from funext fun _ => ofReal_zero, v356608, map_zero]

def w519042 : Prop := ∀ (D : w063846) E r A (P : w290982 D.L D.y₀ E (r := r) A ⊤), w296332 E → D.y₀ ≠ 0 → Ab A (Set.range P.μ) →
  ∃ (D' : w063846) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), w925012 D D' α 0 ∧ D'.y₀ = w343542 α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
    ∃ r', 2 ≤ r' ∧ ∃ P' : w290982 D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.v359527 ∧ ∃ σ, P'.μ σ ≠ 0
theorem w200059 : w519042 := fun D E _ _ P cm z w085426 => by
  obtain ⟨s, a, ⟨R⟩⟩ := rep P D.mem cm w085426
  have := a.card_pos
  obtain ⟨R⟩ := R.v003468 (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, b, c, d, P', e, -⟩ := R.w592866 cm (by omega) z
  exact ⟨D', α, b, c, d, _, by omega, P', e⟩
theorem w236829 : w950166 := fun D E r A P cm _ z w085426 => by
  obtain ⟨D', α, a, -, -, r', b, P', c, d⟩ := w200059 D E r A P cm z w085426
  exact ⟨D', α, 0, a, ⟨⟨1, fun _ => r', fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨c, w722946.1, b, d⟩⟩⟩⟩
end w581521.LT.M
