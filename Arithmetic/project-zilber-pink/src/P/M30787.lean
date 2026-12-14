import P.M27722
import P.M67010
import P.M07810

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v083616)
open w397618 (w340002)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n : ℕ} (c : v405338 μ n) {y : w295602 D.n ℝ} {α : w427199 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}

theorem w936306 (α : w427199 D.n ℚ) : (w343542 α).map ofReal = v083616 α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem w425014 (h : D.v463352 D α) : w964983.w379299 D (w343542 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (w984431 h).1.1), w381899 h.2.2⟩, h.2.2.2⟩
theorem w034682 (h : D.v463352 D α) : N.v298013 D (v083616 α) := w936306 α ▸ w234091.Ab.w556210 (w425014 h).1
def w509748 (π : μ.M ≃ₐ[ℂ] μ.M) (d : Derivation ℂ μ.M μ.M) : Derivation ℂ μ.M μ.M :=
  .mk' (π.toLinearMap ∘ₗ d.toLinearMap ∘ₗ π.symm.toLinearMap) fun a b => by simp
theorem w774783 (d : Derivation ℂ μ.M μ.M) (a : μ.M) : w509748 π d (π a) = π (d a) := congrArg (fun z => π (d z)) (π.symm_apply_apply a)
def pull (u : IsUnit (v083616 α).det) (p : μ.w209100 α π) : v405338 μ n where
  t b := π (c.t b)
  δ b := w509748 π (c.δ b)
  dt i j := by rw [w774783, c.dt]; split_ifs <;> simp
  ch x := π.surjective.forall.2 fun a => by simp only [(p _).1, w774783, c.ch _ a, map_sum, map_mul]
  sp b := by
    have e : ∀ a, w509748 π (c.δ b) a = ∑ q, π (c.δ b (μ.v q)) * μ.ξ ((v083616 α)⁻¹ *ᵥ K.Bᵀ q) a := π.surjective.forall.2 fun a => by
      simp only [w774783, (p _).1, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, c.sp b a, map_sum, map_mul]
    intro a
    simp only [e, fun q => μ.ch ((v083616 α)⁻¹ *ᵥ K.Bᵀ q) a, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
theorem w831363 (u : IsUnit (v083616 α).det) (p : μ.w209100 α π) (w : List (Fin n)) (b : Fin n) :
    (pull c u p).row w b = (π ∘ c.row w b) ᵥ* (v083616 α).map (algebraMap ℂ μ.M) := funext fun k => by
  have e : ∀ a, w.foldr ((pull c u p).δ · ·) (π a) = π (w.foldr (c.δ · ·) a) := fun a => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih]; exact w774783 _ _
  refine (congrArg (w.foldr ((pull c u p).δ · ·)) ((p _).1 _)).trans ((e _).trans ?_)
  rw [← w737934, mulVec_single_one, dotProduct, map_sum]
  exact sum_congr rfl fun i _ => by simp
theorem w936666 (u : IsUnit (v083616 α).det) (p : μ.w209100 α π) (hy : y ∈ D.X) (r : c.w799124 (w343542 α *ᵥ y)) : (pull c u p).w799124 y :=
  ⟨hy, fun b => ⟨((p _).2 y hy).1.2 (r.2 b).1, π.surjective.forall.2 fun a m =>
    (congrArg (· ∈ _) (w774783 _ a)).mpr (((p _).2 y hy).1.2 ((r.2 b).2 a (((p _).2 y hy).1.1 m)))⟩⟩
theorem w835024 {F : Type} [CommRing F] (B : Subring F) {J : w427199 n F} (h : ∀ i j, J i j ∈ B) : J.det ∈ B := by
  rw [det_apply']
  exact B.sum_mem fun σ _ => B.mul_mem (intCast_mem B _) (B.prod_mem fun i _ => h _ _)
theorem inv_mem' {F : Type} [Field F] (B : Subring F) {J S : w427199 n F} (e : J * S = 1) (h : ∀ i j, J i j ∈ B) (d : J.det⁻¹ ∈ B)
    (i j : Fin n) : S i j ∈ B := by
  rw [← inv_eq_right_inv e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine B.mul_mem d (w835024 B fun p q => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [B.one_mem, B.zero_mem, h p q]
theorem w450195 (c' : v405338 μ n) : (of fun b u => c.δ u (c'.t b)) * (of fun u j => c'.δ j (c.t u)) = 1 := Matrix.ext fun b j => by
  rw [one_apply, mul_apply, ← ite_cond_congr (propext eq_comm), ← c'.dt, w303268 c c']
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem w872357 : ∃ l : ℂ →+ ℂ, (∀ z, l z = 0 ↔ IsAlgebraic ℚ z) ∧ ∀ a z, IsAlgebraic ℚ a → l (a * z) = a * l z := by
  obtain ⟨q, h⟩ := (LinearMap.range (Algebra.linearMap w340002 ℂ)).exists_isCompl
  exact ⟨q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm, fun z => (Submodule.coe_eq_zero.trans
    (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h.symm)).trans ⟨by rintro ⟨a, rfl⟩; exact mem_algebraicClosure_iff.1 a.2,
      fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩⟩, fun a z m =>
    map_smul (q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm) (⟨a, mem_algebraicClosure_iff.2 m⟩ : w340002) z⟩
variable {c} in
theorem w069986 (r : c.w799124 y) : (of fun b => μ.val y ∘ c.row [] b) * (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) = 1 := by
  ext b a
  have := (w820043.v078602 r.1 (fun p => w820043.mul r.1 ⟨(r.2 a).2 _ ((μ.hom y r.1).2.1 p).1, rfl⟩ (w409315 r [] b (K.Bᵀ p))) univ).2
  simp only [List.foldr_nil, ← c.sp, c.dt] at this
  rw [← Matrix.mul_assoc, mul_apply, one_apply]
  refine ((sum_congr rfl fun p _ => mul_comm _ _).trans this.symm).trans ?_
  rcases eq_or_ne a b with rfl | e
  · simp [(w820043.v122109 r.1).2]
  · simp [e, e.symm, (w820043.v665726 r.1).2]

theorem w151322 (cn : w108477) (w636601 : w078078) (el : w240050.w159209) : w634307 := fun D K μ n c y B cm r hB hπ => by
  obtain ⟨l, w702372, l1⟩ := w872357
  have hy := r.1
  have on := w069986 r
  generalize K.B * (of fun p a => μ.val y (c.δ a (μ.v p))) = X₀ at on
  obtain ⟨R, hR⟩ : ∃ R : List (Fin n) → Matrix (Fin n) (Fin D.n) ℂ, R = fun w => of fun b => μ.val y ∘ c.row w b := ⟨_, rfl⟩
  have w450000 : ∀ x, R [] *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := fun x => Iff.trans ⟨fun e w b p => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 p)]; exact congrFun (hR ▸ e :) b, fun e => hR ▸ funext fun b => e [] b le_rfl⟩
    (((w636601 D K μ n c).2 y r).1 x).1
  have e0 : R [] * (D.pm y * X₀) = 1 := by
    rw [← Matrix.mul_assoc, show R [] * D.pm y = R [] from ext_iff_mulVec.2 fun x => by
      rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_sub, w450000, mulVec_sub, w234091.Ab.w232268 hy, sub_self], hR, on]
  have e1 : D.pm y * X₀ * R [] = D.pm y := ext_iff_mulVec.2 fun x => by
    rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, ← w450000, mulVec_sub, mulVec_mulVec, hR, on, one_mulVec, sub_self]
  have e2 : D.w046811 y * (D.pm y * X₀) = -I • (D.pm y * X₀) := ext_iff_mulVec.2 fun x => by
    simp only [smul_mulVec, ← mulVec_mulVec, v783488.w851393.w736555 (v783488.w851393.w959996 hy)]
  generalize D.pm y * X₀ = Ξ at e0 e1 e2
  suffices ∀ k (w : Fin k → Fin n), (R (List.ofFn w) * Ξ).map l = 0 from ⟨Ξ, _, e1, fun w b a => (w702372 _).1 (by
    have := congrFun (congrFun (this _ w.get) b) a
    rwa [List.ofFn_get, hR] at this)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | w450000
  · exact fun w => by rw [List.ofFn_zero, e0]; ext b a; exact (w702372 _).2 (by rw [one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  obtain ⟨Z, w512847⟩ : ∃ Z : (Fin k → Fin n) → w427199 n ℂ, Z = fun w => (R (List.ofFn w) * Ξ).map l := ⟨_, rfl⟩
  let T := fun g : w427199 D.n ℝ => R [] * (g.map ofReal * Ξ)
  let S := fun g : w427199 D.n ℝ => R [] * ((w825663 D.L ℂ)⁻¹ * ((g.map ofReal)ᵀ * w825663 D.L ℂ) * Ξ)
  have cr : Continuous fun g : w427199 D.n ℝ => g.map ofReal := continuous_id.matrix_map continuous_ofReal
  have w908345 : Continuous T := continuous_const.matrix_mul (cr.matrix_mul continuous_const)
  have cS : Continuous S := continuous_const.matrix_mul ((continuous_const.matrix_mul (cr.matrix_transpose.matrix_mul
    continuous_const)).matrix_mul continuous_const)
  intro w
  obtain ⟨g1, g2⟩ := closure_minimal (t := {g | S g * T g = 1} ∩ {g | Z w * T g = ∑ u, (∏ j, S g (u j) (w j)) • (T g * Z u)})
    (by
      rintro _ ⟨α, ⟨-, -, ⟨a, -⟩, f, -⟩, rfl⟩
      obtain ⟨π, p, m⟩ := hπ α a f
      have u := w034682 a
      have t : v083616 α * Ξ = Ξ * T (w343542 α) := by
        rw [← Matrix.mul_assoc Ξ, e1, ← Matrix.mul_assoc, ← f, ← w234091.Ab.w595873 (w425014 a).1, ← e1, w936306, Matrix.mul_assoc,
          Matrix.mul_assoc, e0, Matrix.mul_one]
      have st : S (w343542 α) * T (w343542 α) = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc _ (v083616 α), w936306, mul_assoc,
          w954675.w825663 u.2 (mul_nonsing_inv _ u.1), nonsing_inv_mul _ w964983.P.w450018, Matrix.one_mul, e0]
      have r' := w936666 c u.1 p hy (f.symm ▸ r)
      have v : ∀ w b, (μ.val y ∘ (pull c u.1 p).row w b) ᵥ* Ξ = (R w * Ξ * T (w343542 α)) b := fun w b => by
        rw [Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, w831363, hR]
        refine congrArg (· ᵥ* Ξ) (funext fun k => (w820043.v078602 hy (fun i => w820043.mul hy (a := π (c.row w b i))
          (z := μ.val y (c.row w b i)) ?_ (w820043.const hy (v083616 α i k))) univ).2)
        have := ((p _).2 y hy).1.2 (f.symm ▸ w616247 r w b i)
        exact ⟨this, (((p _).2 y hy).2 this).trans (congrArg (μ.val · _) f)⟩
      replace m : ∀ b, (pull c u.1 p).t b ∈ B := m
      generalize pull c u.1 p = c' at r' v m
      have j := w450195 c c'
      have w630743 := fun b u => (hB _ (m b)).2.2.2 u
      have d := w835024 B (J := of fun b u => c.δ u (c'.t b)) w630743
      have w367541 := inv_mem' B j w630743 ((hB _ d).2.2.1 (left_ne_zero_of_mul_eq_one ((w820043.mul hy ⟨(hB _ d).1, rfl⟩ ⟨w835024 (μ.O y).toSubring
        (J := of fun u j => c'.δ j (c.t u)) fun u j => (r'.2 j).2 _ (r.2 u).1, rfl⟩).2.symm.trans (by
          rw [← det_mul, j, det_one]; exact (w820043.v122109 hy).2))))
      have dot : ∀ {s : w295602 D.n μ.M} (a), (∀ i, s i ∈ μ.O y) → w820043 μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) (((μ.val y ∘ s) ᵥ* Ξ) a) :=
        fun a h => w820043.v078602 hy (fun i => w820043.mul hy ⟨h i, rfl⟩ (w820043.const hy _)) univ
      have w723876 : ∀ u e a, w820043 μ y (c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) ((R u * Ξ) e a) := fun u e a => hR ▸ dot a (w616247 r u e)
      have w525842 : ∀ b a, w820043 μ y (c.δ a (c'.t b)) (T (w343542 α) b a) := fun b a => ⟨(hB _ (w630743 b a)).1, by
        have := (w820043.v078602 hy (fun e => (w723876 [] e a).mul hy ⟨(hB _ (w630743 b e)).1, rfl⟩) univ).2
        simp only [w737934, List.foldr_nil, ← c.ch, e0, one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
        rw [← this, ← Matrix.one_mul (T _), ← e0, ← v, ← (dot a (w616247 r' [] b)).2, w737934, List.foldr_nil]⟩
      have vS : S (w343542 α) = of fun u j => μ.val y (c'.δ j (c.t u)) := left_inv_eq_right_inv st (Matrix.ext fun b a => by
        refine (w820043.v078602 hy (fun u => (w525842 b u).mul hy ⟨(hB _ (w367541 u a)).1, rfl⟩) univ).2.symm.trans
          ((congrArg _ (congrFun (congrFun j b) a)).trans ?_)
        rw [one_apply, one_apply]; split_ifs; exacts [(w820043.v122109 hy).2, (w820043.v665726 hy).2])
      refine ⟨st, Matrix.ext fun b a => ?_⟩
      have sp : ∀ s ∈ Submodule.span B {s | ∃ u e, u.length < k ∧ s = c.row u e},
          ∃ z, w820043 μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) z ∧ l z = 0 := fun s h => by
        induction h using Submodule.span_induction with
        | mem s h =>
          obtain ⟨u, e, h, rfl⟩ := h
          exact ⟨_, w723876 u e a, by simpa using congrFun (congrFun (ih _ h u.get) e) a⟩
        | zero => exact ⟨0, (congrArg (w820043 μ y · _) (zero_dotProduct _)).mpr (w820043.v665726 hy), map_zero l⟩
        | add s s' _ _ h h' =>
          obtain ⟨z, h1, h2⟩ := h; obtain ⟨z', h3, h4⟩ := h'
          exact ⟨_, (congrArg (w820043 μ y · _) (add_dotProduct s s' _)).mpr (h1.add hy h3), by rw [map_add, h2, h4, add_zero]⟩
        | smul x s _ h =>
          obtain ⟨z, h1, h2⟩ := h
          exact ⟨_, (congrArg (w820043 μ y · _) (smul_dotProduct x.1 s _)).mpr (w820043.mul hy ⟨(hB _ x.2).1, rfl⟩ h1),
            by rw [l1 _ _ (hB _ x.2).2.1, h2, mul_zero]⟩
      obtain ⟨z, w617143, w020316⟩ := sp _ ((cn D K μ n c).2 n c' B (fun i => ⟨fun x h => (hB x h).2.2.2 i, fun j => ⟨w630743 j i, w367541 i j⟩⟩) k w b)
      have pm := fun u : Fin k → Fin n => B.prod_mem (t := univ) fun j _ => w367541 (u j) (w j)
      have w209388 := (w617143.add hy (w820043.v078602 hy (fun u : Fin k → Fin n => w820043.v078602 hy (fun e => ((w820043.v227210 hy (fun j =>
        ⟨(hB _ (w367541 (u j) (w j))).1, rfl⟩) univ).mul hy (w525842 b e)).mul hy (w723876 (List.ofFn u) e a)) univ) univ)).2
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, of_apply, sub_add_cancel,
        (dot a (w616247 r' _ b)).2, v] at w209388
      have w592850 := fun b a => (w525842 b a).2 ▸ (hB _ (w630743 b a)).2.1
      have w656684 := fun u : Fin k → Fin n => (w820043.v227210 hy (fun j => ⟨(hB _ (w367541 (u j) (w j))).1, rfl⟩) univ).2 ▸ (hB _ (pm u)).2.1
      have := congrArg l w209388
      simp only [of_apply] at w656684
      rw [mul_apply] at this
      simp only [map_add, w020316, zero_add, map_sum, mul_comm _ (T (w343542 α) _ a), mul_assoc, l1 _ _ (w592850 _ _), l1 _ _ (w656684 _)] at this
      simp only [w512847, vS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply (N := T _), mul_apply (M := T _), map_apply,
        of_apply, mul_sum, mul_comm _ (T (w343542 α) _ a)]
      exact this)
    ((isClosed_eq (cS.matrix_mul w908345) continuous_const).inter (isClosed_eq (continuous_const.matrix_mul w908345)
      (continuous_finset_sum _ fun u _ => (continuous_finset_prod _ fun j _ => cS.matrix_elem _ _).smul
        (w908345.matrix_mul continuous_const)))) (((el D).1 y cm).2.2 (Real.pi / k))
  have t : T (NormedSpace.exp (ad D.L ℝ ((Real.pi / k) • y))) = exp (-(Real.pi / k * I)) • 1 := by
    rw [← e0, ← Matrix.mul_smul]
    refine congrArg (R [] * ·) (ext_iff_mulVec.2 fun x : Fin n → ℂ => ?_)
    rw [← mulVec_mulVec, smul_mulVec]
    refine w240050.w769822.w921032 _ ?_
    rw [← w108612, show v337716 ((Real.pi / k) • y) = (Real.pi / k : ℂ) • v337716 y from funext fun i => by simp [v337716], w758509, smul_mulVec,
      mulVec_mulVec, show ad D.L ℂ (v337716 y) * Ξ = _ from e2, smul_mulVec, smul_smul, mul_neg]
  simp only [Set.mem_setOf_eq, t, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at g1 g2
  rw [(eq_inv_smul_iff₀ (exp_ne_zero _)).2 g1, sum_eq_single w (fun u _ e => by
    obtain ⟨j, e⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ j) (by simp [e]), zero_smul]) (by simp), smul_comm] at g2
  have := smul_right_injective _ (exp_ne_zero _) g2
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin, ← exp_neg, neg_neg,
    ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 w450000.ne' : (k : ℂ) ≠ 0), exp_pi_mul_I, neg_smul, one_smul] at this
  exact Matrix.ext fun b a => CharZero.eq_neg_self_iff.1 (congrFun (congrFun (w512847 ▸ this :) b) a)

theorem w356084 (h : D.v463352 D α) : ∃ d, w933418.w940399 D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => (w425014 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _)))
  have i := mul_nonsing_inv α u
  have w807418 : ∀ (A : w427199 D.n ℚ) (m : ℕ) i j, (((m * A.den : ℕ) : ℚ) * A i j).den = 1 := fun A m i j => by
    rw [← A.num_div_den i j, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]
    exact_mod_cast Rat.den_intCast (m * A.num i j)
  refine ⟨α⁻¹.den * α.den, Nat.pos_of_ne_zero (mul_ne_zero α⁻¹.den_ne_zero α.den_ne_zero), h.2.2, α⁻¹, ⟨w954675.v308409 h.2.2.1 i,
    fun y hy => ?_⟩, nonsing_inv_mul α u, i, fun p q => ⟨w807418 _ _ _ _, mul_comm α.den _ ▸ w807418 _ _ _ _⟩⟩
  obtain ⟨x, m, rfl⟩ := (w984431 h).2 hy
  change w343542 α⁻¹ *ᵥ w343542 α *ᵥ x ∈ _
  rwa [mulVec_mulVec, ← w932100, nonsing_inv_mul α u, w261683, one_mulVec]
theorem v584202 {T : w397618.w534253} {A : Subgroup T.G} {x : T.X} {a : T.F} {z : ℂ} : Val A x a z → Val ⊥ x a z :=
  fun ⟨j, f, _, g, _, h⟩ => ⟨j, f, by rintro _ rfl; simp, g, by rintro _ rfl; simp, h⟩
variable {c} in
theorem w309294 (r : c.w799124 y) : ∀ᶠ x in 𝓝[D.X] y, c.w799124 x := by
  have e := fun a h => ((μ.hom y r.1).2.2.2 a h).2.2.1
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => e _ (r.2 b).1,
    eventually_all.2 fun b => eventually_all.2 fun p => e _ ((r.2 b).2 _ ((μ.hom y r.1).2.1 p).1)] with x m h h'
  exact ⟨m, fun b => ⟨h b, fun a o => c.sp b a ▸ sum_mem fun p _ => mul_mem (h' b p) (w320728 m o _)⟩⟩

theorem v343061 (va : w026662) (w636601 : w078078) (w934057 : w634307) (pl : w221513) : w275580 := fun T D o m K μ ψ n a c x L w265582 hc w510753 w273546 hL ι κ _ _ z f w b li e i => by
  have r := w510753 x w273546
  have w590779 := fun i j => let ⟨_, h⟩ := (hL _).1 (f i j).2; ((w265582.val _ _ _).1 (v584202 h)).1
  have ev : ∀ y, c.w799124 y → (∀ i j, ψ (f i j) ∈ μ.O y) → ∀ i k, w820043 μ y ((∑ j, ψ (f i j) • c.row (w j) (b j)) k)
      (∑ j, μ.val y (ψ (f i j)) * μ.val y (c.row (w j) (b j) k)) := fun y r h i k => by
    rw [Finset.sum_apply]; exact w820043.v078602 r.1 (fun j => w820043.mul r.1 ⟨h i j, rfl⟩ ⟨w616247 r _ _ k, rfl⟩) univ
  refine pl D K μ _ (fun v h => by simp [sum_dotProduct, (w636601 D K μ n c).1 v h]) _ r.1 (fun k => (ev _ r w590779 i k).1) ?_
  filter_upwards [w309294 r, eventually_all.2 fun i => eventually_all.2 fun j => ((μ.hom _ r.1).2.2.2 _ (w590779 i j)).2.2.1]
    with y r h cm
  obtain ⟨x, rfl⟩ := o.im.1.ge r.1
  have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => w265582.cm x cm g _ ((w265582.val _ _ _).2 ⟨p, rfl⟩)
  obtain ⟨Ξ, G, g1, g2⟩ := w934057 D K μ n c _ (ψ.range ⊓ (μ.O (o.pr x)).toSubring) cm r (by
    rintro _ ⟨⟨g, rfl⟩, p⟩
    exact ⟨p, al g p, fun s => ⟨⟨g⁻¹, map_inv₀ _ _⟩, ((μ.hom _ r.1).2.2.2 _ p).1 s⟩, fun i => ⟨⟨_, (hc i).2 g⟩, (r.2 i).2 _ p⟩⟩)
    fun α h s => by
      obtain ⟨g, rfl⟩ := (o.inj.2 α).2 (w356084 h)
      obtain ⟨π, p, -⟩ := (va T).2.1 g
      obtain ⟨π', p1, p2⟩ := w265582.pull g π p
      exact ⟨π', p1, fun b => ⟨⟨_, (p2 _).trans (congrArg π' (hc b).1)⟩, ((p1 _).2 _ r.1).1.2 (s.symm ▸ (r.2 b).1)⟩⟩
  have q : ∀ i s, ((μ.val (o.pr x) ∘ ∑ j, ψ (f i j) • c.row (w j) (b j)) ᵥ* Ξ) s =
      ∑ j, μ.val (o.pr x) (ψ (f i j)) * ((μ.val (o.pr x) ∘ c.row (w j) (b j)) ᵥ* Ξ) s := fun i s => by
    simp only [vecMul, dotProduct, Function.comp_apply, (ev _ r h i _).2, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [← g1, ← vecMul_vecMul, show _ ᵥ* Ξ = 0 from funext fun s => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, (congrArg (· ∈ w340002) (q i s)).mpr (sum_mem fun j _ => mul_mem (mem_algebraicClosure_iff.2 (al _ (h i j)))
      (mem_algebraicClosure_iff.2 (g2 _ _ s)))⟩) ?_ i), zero_vecMul]
  have t : ∀ k, ∑ i, z i * μ.val (o.pr x) ((∑ j, ψ (f i j) • c.row (w j) (b j)) k) = 0 := fun k =>
    (w820043.v078602 r.1 (fun i => w820043.smul r.1 (z i) ⟨(ev _ r h i k).1, rfl⟩) univ).2.symm.trans
      ((congrArg _ ((Finset.sum_apply _ _ _).symm.trans (congrFun e k))).trans (w820043.v665726 r.1).2)
  refine (sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_sum _ _ _)).trans (sum_comm.trans (sum_eq_zero fun k _ => ?_))
  simp only [← mul_assoc, ← sum_mul, Function.comp_apply, t, zero_mul]

end w581521.w704916.P
