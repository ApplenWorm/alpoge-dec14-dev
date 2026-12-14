import P.M94434
import P.M82318
import P.M26085
import P.M32523

set_option autoImplicit false
noncomputable section
namespace w399838.w463310.w588642
open Matrix MvPolynomial w581521 w581521.w063846 v999912 Filter Topology
open w810138 (w478944)
variable {D : w063846} {r r' s b b' M : ℕ} {ζ : V s}

def w962180 (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem w892714 {i : Fin r} {x : V r} (h : x i ≠ 0) : w962180 i x i = 1 := inv_mul_cancel₀ h
theorem w231036 {i : Fin r} {x x' : V r} (h : w478944 x x') : w962180 i x' = w962180 i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [w962180, w962180, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem w041526 {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : w962180 i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem w095716 (w457948 : v783488.v824674) (c : v783488.w122178 D) {θ : w295602 D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.w414667) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => w962180 i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((w457948 D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem w990779 {x w : ℝ} {c : ℕ} (l : c ≤ b) (w747348 : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ w857491 b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 w747348
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : w295602 D.n ℝ → V r) (θ' : w295602 D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def v129527 : Set (w295602 D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (w962180 i (θ y)) (h m) ≠ 0}
def ψ (y : w295602 D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (w962180 i (θ y)) (h m))⁻¹) (Fin.append (w962180 i (θ y)) (w962180 i' (θ' y)))
variable {θ θ' i i' h}
theorem w155750 (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (w962180 i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem w587725 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (w962180 i (θ y)) (w962180 i' (θ' y)) l := Fin.append_right _ _ l
theorem w997924 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = w962180 i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem w693812 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = w962180 i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (w457948 : v783488.v824674) (lv : w581521.F.w249175) (c : v783488.w122178 D) {𝒯 w942810} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' w942810) (w654583 : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, w417379 ζ (b + 1) (h m)) (g : w607228 ζ b {p | ∃ u u', w547025 D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ v129527 θ θ' i i' h, ∃ γ ∈ D.w499190 M, ‖v089970 γ y‖ ≤ w857491 b' ‖ψ θ θ' i i' h y‖) : w751243 D M θ' ζ b' (v129527 θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [w693812]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := w095716 w457948 c B.w499379 u v
    obtain ⟨a3, w560602⟩ := w095716 w457948 c B'.w499379 u v'
    have w531508 : ∀ m, AnalyticAt ℂ (fun x => eval (w962180 i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((w240050.Ab.w889202 c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (w531508 m).continuousAt.eventually_ne (w m))))), fun k => (w240050.Ab.w821142 c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [w155750]; exact (w531508 m).inv (w m)
    · simp only [w997924]; exact a2 k
    · simp only [w693812]; exact w560602 k
  · have m : v089970 γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := w231036 (i := i) ((B.sep y u _ m).2 ⟨γ, w234091.w912113 w654583 a, rfl⟩)
    obtain ⟨e', f'⟩ := w231036 (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, w417379 ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (w338266 (w614314 (w719141 j a) w111565) l')).1
  have w456038 : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (w338266 w111565 (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (w587725 y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (w338266 (w099678 (Fin.natAdd_injective _ 2) a) (by omega))
  have w087246 : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have w105579 : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := w041526 ((w087246 i).symm.trans (w456038 _ ((w997924 y i).trans (w892714 v))))
  obtain ⟨e2, f2⟩ := w041526 ((w105579 i').symm.trans (w456038 _ ((w693812 y i').trans (w892714 v'))))
  have w475049 : ∀ j, p (Fin.castAdd _ j) * eval (w962180 i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (w099678 (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext w087246, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (w997924 y), w155750, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (w475049 j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [w155750]; exact (eq_inv_of_mul_eq_one_left (w475049 j)).symm
  · rw [w997924, w087246, e1]
  · rw [w693812, w105579, e2]

theorem w225675 {y} (u : y ∈ v129527 θ θ' i i' h) : ‖w962180 i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖w962180 i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => w997924 (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (w892714 u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem v616128 {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ v129527 θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.w987572 D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, w570428⟩ := w225675 u
  have w074350 := (w155750 y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have w809400 := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖w962180 i (θ y) l‖ / ‖w962180 i (θ y)‖ := fun l => by
    rw [w962180, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [w155750, e, map_prod, eval_X, norm_inv, norm_prod] at w074350 w809400
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ w809400 (w074350.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ w570428
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) w809400.le

theorem w147498 (w457948 : v783488.v824674) (lv : w581521.F.w249175) (wz : w234091.w023450) (fr : w846000) (w582664 : w456900) : w199933 := by
  rintro D C K M s ζ b b' ⟨⟨B, w942729, ⟨M0, w654583, -⟩, r1, r2, w320304⟩, ⟨k, w456038, wt, t, Q, t1, hQ⟩, ⟨nu, w222759⟩, co, w779923⟩ l
  classical
  have w101995 := (C.base 3 three_pos dvd_rfl).1
  have w989057 := (C.base M M0 w654583).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := w693945.w220534 B
  have w747348 : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have w966260 : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) w942729.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → w685206 K.tow122178 (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (w962180 (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← w228282.w145791 (hQ J).1, w962180, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => v129527 (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact w693945.v665522 B (w693945.w857491 B (w693945.v381367 r1) (w693945.ad (j := 0) B w966260 w747348)) (w693945.v665522 B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact w693945.w857491 (j := 0) B (c (by decide)) r1)) (w693945.v381367 r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl w101995 K.tow122178 y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := w101995.model.w344779 y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (w989057.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) w457948 lv K.tow122178 w101995 w989057 w654583
    ((w693945.ad B (c (by decide)) (w693945.ad B (w693945.v381367 r1) (w693945.v381367 r2))).trans l) ((w693945.ad (b := 3) B (w693945.v381367 le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨w338266 (hQ J).2.1 b.le_succ, w338266 (w239723 T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) w779923 fun y u => by
    obtain ⟨γ, g1, g2⟩ := w222759 y u.1 _ (by positivity) (v616128 m r1 rfl u)
    obtain ⟨τ, w731638, w969539⟩ := co γ g1
    refine ⟨_, w969539, w990779 ((w693945.v665522 B (w693945.v665522 B (w693945.v381367 w942729.1) (w693945.v381367 le_rfl)) (w693945.v665522 B (w693945.v381367 le_rfl) (w693945.ad (j := 0) (a := b) B le_rfl w747348))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [v286093.w963817, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (w753684 (w988733 w731638) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B w942729 w320304 wt.1 w456038 r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, w582664 D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (w693945.w641148 B) w654583
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (w693945.w400815.trans_le ((w693945.w743159 (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / w685206 K.tow122178 (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, w155750, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (w997924 (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 w747348
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    w990779 (w693945.v381367 le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end w399838.w463310.w588642
