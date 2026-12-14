import P.M32134
import P.M02029
import P.M86423

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
open w581521.w441269 (w254209 w892880 w853093 v201174 v424999 w514042 v568754 w145145 w943200 w022185 v080436 w934137 w691908 w602770)
open w581521.W (w039537 w093127 w137743)
open w581521.w926680 (w871141)
variable {D : w063846} {J : w295602 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 w123794 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {σ τ : w509195} {x y : w295602 D.n ℂ} {X Y K K' : w892880 ι} {U : Finset ι}
  {t : w427199 D.n ℚ}

theorem w343873 (x : w295602 D.n ℂ) : w441269.w391106 ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem w540095 (a : w853093 E X) (b : w853093 E Y) : w853093 E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem w727561 (U : Finset ι) : w514042 U = 1 - (v424999 U + v424999 U) := by
  rw [w514042, v424999, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem w879955 : w514042 U * X = X * w514042 U ↔ v424999 U * X = X * v424999 U := by
  rw [w727561]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem w923417 {n : ℕ} (w : w295602 n ℂ) : ∃ a b : w295602 n ℝ, w = v337716 a + I • v337716 b ∧
    ∀ M : w427199 n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [v337716, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : w254209 D J E h ν 𝔪 ρ)
include R
theorem w779794 (o : w022185 E h ν 𝔪 K K') : w254209 D J E h ν 𝔪 (w441269.w391106 ρ K K') := by
  obtain ⟨i, w456038, w475049, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [w343873, w343873, w343873, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [w343873]; exact w540095 (w540095 w475049 (R.w536605 k)) w456038
  · rw [w343873, w343873, conjTranspose_mul, conjTranspose_mul]
    have := R.w313531 x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [w343873] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [w343873]; exact (o.w831843 _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.w831843 X a).1
    exact ⟨x, by rw [w343873, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [w343873, z, mul_zero, zero_mul]⟩
  · rw [w343873, w343873, R.w375690, mul_smul_comm, smul_mul_assoc]
    have c := o.w067924 σ
    generalize v201174 (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem w877122 : w441269.w728383 (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (v337716 J) (B D.L (v337716 J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, w898305 R, w898305 R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [v201174, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem w608342 {v : w295602 D.n ℝ} (a : w581521.L.w728383 D.L J v) (σ : w509195) : w441269.w728383 (ν σ) (ρ (S σ.symm (v337716 v))) :=
  (w877122 R).2 (by rw [← w442634, ← w442634, w936305.1 a, w669223, neg_neg])
variable (a2 : w810138.F.w410957)
include a2
open Classical in
theorem w817836 (σ : w509195) : ∃ P ∈ Submodule.span ℝ (w093127 '' w137743 D), ∀ τ v,
    ρ (S τ (v337716 (P *ᵥ v))) = if v921748 E (σ.trans τ) (.refl ℂ) then ρ (S τ (v337716 v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, w507880, -, w742904, w321930, T, T1, -⟩ := w031609 cm
  obtain ⟨ω, w641236, w442321⟩ := w267705 R a2 w507880 w742904
  have ind : ∀ s : Finset w509195, ∃ P ∈ Submodule.span ℝ (w093127 '' w137743 D), ∀ τ v,
      ρ (S τ (v337716 (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (v337716 v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, w261683⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (w093127 ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (w093127 ω)) (Submodule.span ℝ (w093127 '' w137743 D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (w641236 z) (b z), w932100 ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, w683127, w566575, w683127, show v337716 (w093127 ω *ᵥ _) = _ from w452238 ω _]
        push_cast
        rw [w580222 cm σ w507880 w742904, w580222 cm z w507880 w742904, w768669, map_add, w768669, w226551, map_smul, map_add, map_smul, w442321, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ w507880 w742904
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (w321930 _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : v080436 E h ν 𝔪 w123794 U)
include l
theorem w147486 (e : ∀ x, ρ (w871141 t *ᵥ x) = w514042 U * ρ x * w514042 U) : ∃ P ∈ Submodule.span ℝ (w093127 '' w137743 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, w039537 t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have w513829 := w915505 R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := w817836 R a2 σ
  refine ⟨P, p1, fun z => (w316633 R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => w369817 (w729313 R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (w729349 v)
    rw [if_pos (show v921748 E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show v337716 (w729349 v) = v083616 v from rfl, w111301,
      show v337716 0 = (0 : w295602 D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (w295602 D.n ℂ), (∀ x ∈ W, v337716 x ∈ V) ∧
      ∀ N : Submodule ℂ (w295602 D.n ℂ), (∀ x ∈ W, v337716 x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (v337716 '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have w384715 : ∀ x ∈ V, S σ.symm x ∈ w925012 E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (w249330.2 fun τ => (em _).imp_right fun p => by
      rw [w589823, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := w977379 R (l.w942729.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (w225435 σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ w925012 E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← w233855 σ y, w065197 R c u1 d, w233855]
    obtain ⟨c, d, f, g⟩ := w923417 u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← w108612]
      exact inj _ (by rw [map_neg, ← w532108, ← w532108, w474321, w474321]; exact neg_mem (w575322 R _ (w575322 R _ u1))) ((w877122 R).1 b))
    have g2 := g (w093127 t) (inj (w871141 t *ᵥ u) (w249330.2 fun τ => (w249330.1 u1 τ).imp_right fun z => by
      rw [w226551, w226551, e, z, mul_zero, zero_mul]) (by rw [w226551, e, w879955.2 (l.w942729.2.2 _ a), mul_assoc, l.w723876.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← w936305, ← w925571 w513829] at g1
    have k : ∀ v ∈ D.pp J, w039537 t v = v → ∀ x ∈ V, B D.L (v337716 v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← w442634]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, w904744 R _ z⟩
    rw [w474321, w233855, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => w369817 (v253188 w513829 (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [w434389]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [w233855]), rfl⟩))
    have f := w384715 _ c
    rw [w225435] at f
    rw [neg_sub, ← w898305 R] at d
    rw [← w233855 σ (B D.L _ y), ← w065197 R f (by rw [w474321]; exact w575322 R _ (w384715 y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, w198395 y] at c
    rw [toBilin'_apply', ← w990561, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem w686974 : ∃ t, (∀ x, ρ (w871141 t *ᵥ x) = w514042 U * ρ x * w514042 U) ∧ D.v463352 D t ∧ t * t = 1 ∧ (∀ ω ∈ w137743 D, ω * t = t * ω) ∧
    w039537 t J = J := by
  have R' := w779794 R l.w723876
  obtain ⟨t, e⟩ := w742493 R a2 (LinearMap.mulLeft ℂ (w514042 U) ∘ₗ LinearMap.mulRight ℂ (w514042 U)) fun v =>
    ⟨R'.ran (v083616 v), w389935 R' (w613819 v), by have := w751745 R' (v083616 v); rwa [w111301] at this⟩
  replace e : ∀ x, ρ (w871141 t *ᵥ x) = w441269.w391106 ρ (w514042 U) (w514042 U) x := e
  have e' := fun x => (e x).trans (w343873 x)
  have hb : ∀ x y, w871141 t *ᵥ B D.L x y = B D.L (w871141 t *ᵥ x) (w871141 t *ᵥ y) := fun x y => w729313 R fun σ => by
    simp only [w226551, w474321, e, w904744 R, w904744 R']
  have tt : ∀ x, w871141 t *ᵥ w871141 t *ᵥ x = x := fun x => w729313 R fun σ => by
    rw [w226551, w226551, e', e']
    linear_combination (norm := noncomm_ring) l.w723876.inv.1 * ρ (S σ x) * w514042 U * w514042 U + ρ (S σ x) * l.w723876.inv.1
  have hj : ∀ x, w871141 t *ᵥ B D.L (v337716 J) x = B D.L (v337716 J) (w871141 t *ᵥ x) := fun x => w729313 R fun σ => by
    rw [← σ.symm_symm, w226551, e, w898305 R', w898305 R, w226551, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => w865829 (by rw [← mulVec_mulVec, w498826, w498826, tt, one_mulVec])
  have w210497 : w039537 t J = J := w369817 (sub_eq_zero.1 (w950121 (w915505 R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, w452238, ← hb, hj, sub_self]))
  have hq : Top.U.w949582 D.L D.L t := fun x => ext_iff_mulVec.2 fun v => w865829 (by simp only [← mulVec_mulVec, w721392, w498826 t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, w210497⟩
  · have := Top.U.w066167 (L := D.L) (L' := D.L) (α := w343542 t) (fun y => w954675.w715738 (hq.v508012 ℝ) ((w932100 t t).symm.trans
      ((congrArg w343542 t1).trans w261683))) ((w770728 R.mem.1).ge a)
    rwa [show w343542 t *ᵥ J = J from w210497, w770728 R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := w811852 R a
    exact ext_iff_mulVec.2 fun v => w865829 (w729313 R fun σ => by
      simp only [← mulVec_mulVec, w498826, w226551, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem v036057 : w602770 := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => w779794 R, fun w123794 U K K' l o tr s1 s2 w624511 => by
  have R' := w779794 R o
  obtain ⟨t, a1, a2'⟩ := w686974 R a2 (l 0)
  obtain ⟨t', w747348, w583709⟩ := w686974 R' a2 (l 1)
  have a : w691908 ρ (w514042 (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).w723876.inv.1, mul_one]
  have b : w691908 (w441269.w391106 ρ K K') (w514042 (U 1)) t' := fun x => by rw [w747348, mul_assoc, (l 1).w723876.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, w624511, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', w583709⟩, fun v c d => w369817 (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨w147486 R a2 (l 0) a1, w147486 R' a2 (l 1) w747348⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (v337716 v))) (R.ran _) (w608342 R ((w925571 (w915505 R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← w226551, ← w452238, show w039537 t v = -v from d 0, w669223, map_neg, map_neg, neg_mul]
  · rw [← w343873, ← b, ← w226551, ← w452238, show w039537 t' v = -v from d 1, w669223, map_neg, map_neg, neg_mul]⟩

end w581521.LT.A
