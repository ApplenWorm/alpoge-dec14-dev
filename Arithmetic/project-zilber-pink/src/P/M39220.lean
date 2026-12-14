import P.M58463
import P.M84981

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix w581521.w380013 w581521.w380013.K w581521.L Filter Topology
open w692049 (w042895 v558972 v080436 w277309)
open w933418 (w940399 v159054 v083616)
open w964983.P (w902096)
variable {D : w063846} {C : D.v410370} {p : ℕ}

open MvPolynomial hiding funext in
theorem w945699 (cn : w964983.w731612) (sl : w234091.SL) (w419095 : w624951.w190434) (c2 : F.w171972) : w007593 := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', w450000, w'⟩ := b.full
  obtain ⟨T, t⟩ := (w856632 D 1 M m).1
  have : ∀ z ∈ D.X, ¬ w810138.w478944 (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 w042049 using this
  obtain ⟨j, g, g1, g2, w731638⟩ : ∃ j g, D.w387038 M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.w499190 3, γ ∉ D.w499190 M → g (v089970 γ y) = 0 := by
    have u := w638585 ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => v159054 β y ∈ D.X ∧
      ¬ w810138.w478944 (C.θ M (v159054 β y)) (C.θ M y)) (fun β => P (v159054 β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (w042049 _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (w316940 c)
    have v : v089970 γ y = v089970 δ (v159054 β y) := by rw [← w149260, r, w354353, w149260]
    have v' : v159054 β y = v089970 (δ⁻¹ * γ) y := by rw [w964983.P.w963817, v, ← w964983.P.w963817, inv_mul_cancel, w964983.P.v834731]
    have x := w964983.P.w893910 (w257436.1 (mul_mem (inv_mem (w912113 h3 e')) c)).1 q
    have z : v159054 β y ∈ D.X ∧ ¬ w810138.w478944 (C.θ M (v159054 β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (w581521.w240050.w707307.v456095 c2 (mul_mem (w912113 h3 o)
        (mul_mem (inv_mem (w912113 h3 e')) c)) q ((w964983.P.w963817 _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have w456816 := w414554 (w162713 w i) h3
  have a1 := mul_add k κ j ▸ w186267 a (w638585 w456816 j)
  have a2 := mul_add k κ j ▸ w186267 (w638585 w456816 κ) g1
  obtain ⟨S, s1, -⟩ := w408417 cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have w983981 : ∀ G, D.w387038 M (k * (κ + j)) G → (∀ γ ∈ D.w499190 3, γ ∉ D.w499190 M → v728589 (k * (κ + j)) (w430843 γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (w810138.F.v343061 (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (w810138.F.v343061 (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, w624511⟩ := w408417 cn sl m a
    obtain ⟨P, -, p1, p2, w042049⟩ := w419095 D 3 k _ _ _ S w w624511
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (w810138.F.v343061 (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((w042049 x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (w905297 (p2 l) (C.θ 3 x i) (w810138.F.v343061 (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show v728589 _ _ G x = G x
    rw [v728589, w149260, a.2 γ d _ x.2, w743427, mul_div_cancel_left₀ _ (pow_ne_zero _ (w743427 γ ▸ (w337968 cn (w316940 d) x.2).1))]
  have a3 : ∀ d : ℂ, D.w387038 M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(w902096 D).add_mem ((w902096 D).smul_mem a1.1 d) ((w902096 D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, w983981 _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [v728589, w149260, w731638 γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← w149260] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : w579524 D C p} {P : w300491 e}
theorem w619421 (h : P.a ∈ w784683 D p 3) (M : ℕ) : w765278 M P.a P P.y P.E := ⟨h, 1, w932978, 1, Nat.coprime_one_left p, 1, w150567,
  (w221738 _).symm, by rw [w410623], by rw [K.w501138, Matrix.mul_one]⟩
theorem w052674 {b γ} (h2 : 2 < p) (B : w053045 P b γ) : w925012 P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := w790433 e.hH.1 m
  have u : ∀ {g g' : w427199 e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, w476069.w740360 (e.v224196 h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, w476069.w740360 (e.v224196 h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← w559729.w600122, ← w559729.w600122, ← w559729.w045393]
  exact (w559729.w179757 (Λ := ⊤) ⟨(w951185 e.hH.1 _).w667625 m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem w411932 {j M E κ m : ℕ} {k k' : w427199 D.n (w119390 p)} {α β f y} (l : v080436 p M) (a : α ∈ w357067 D j M k) (b : β ∈ w357067 D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : v115716 C e.v κ f (v159054 α (v159054 β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : w427199 D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ w692049.w962158 (p ^ j) α ∧ w692049.Eqv p M α 1 ∧
      e.v.ν (f (w692049.w343542 α *ᵥ y)) ≤ v558972 C e.v (w692049.w343542 α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := w138600 a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ w739145 c, w557443 l.1 (w206640.2 fun r => by
    rw [w439922, w410623, ← u]
    exact (w206640.1 a.2 r).w040872 (w206640.1 b.2 r) (norm_nonneg _) (w274327 v387606 a.1) ((w206640.1 b.2 r).symm.w471698 (w968726 r M)
      (w274327 v387606 b.1))), (div_le_iff₀' (pow_pos (w285094 e.v (c.2.1.2 y q)).1 κ)).1 (w354353 α β y ▸ s :)⟩

theorem v121985 (alg : w655437) (w959335 : w288750) (w599009 : F.w997614) : w357193 := fun red w685942 _ _ w059037 w733864 w338389 pr pos nb w875373 ho w244205 D C g w996693 => by
  obtain ⟨n₁, h, red⟩ := red D C g w996693
  obtain ⟨n₂, -, w685942⟩ := w685942 D C g w996693
  obtain ⟨n₃, -, pos⟩ := pos D C g w996693
  obtain ⟨n₄, -, nb⟩ := nb D C g w996693
  obtain ⟨w337845, -, w875373⟩ := w875373 D C g w996693
  obtain ⟨n, -, ho⟩ := ho D C g w996693
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + w337845), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 w045498 G A B w w603763 hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨w965044, d⟩ := w685942 p e o (by omega) Λ P h b 1 mk ⟨_, (w790433 e.hH.1 m).1, (w790433 e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have w012489 := (nb P w965044).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at w012489
  obtain ⟨v₁, u₁⟩ := w012489 (w052674 (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, w188269, u₃, mv, w236842⟩ := w045498.w756910 N P h b h₁ Q Λ w965044 Δ mk w603763.y.1 (d.symm ▸ (w371469 w).2) w603763.y.2
  obtain ⟨k, w093647, g₄, u₄⟩ := w603763.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 v387606.one_lt
  have p0 := one_pos.trans p1'
  have w069785 := pow_pos v387606.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, w575353, r1, r2, w080042⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : w300491 e} {Δ : v930162 Λ P} {ρ U v g}, Δ.w662836 ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.w662836 (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 w575353)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace w188269 := on w188269 (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 w575353)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := w619421 (P := P) (B.1.symm ▸ w932978)
  rw [B.1] at a₁
  have a₄ := w619421 k
  have w535036 := w115923 G.1
  obtain ⟨x, x1, ω, β₀, w747348, w583709, w462446, w810668⟩ := w244205 D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (w959335 D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have w582664 : ∀ S : Set (w295602 D.n ℝ), S ⊆ w059429 (D.w499190 M) S := fun S z a => ⟨1, one_mem _, z, a, (w964983.P.v834731 z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V w188269.1 w188269.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, w317976, rfl, w589688⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P w965044).2 _ V v₂ 1 w188269).1).1 M _ _ _ a₂
    have q := (w875373 p e o (by omega) M _ Λ P w965044 _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) w188269 a₂).1 _ (cl U _ w535036)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ w317976
    obtain ⟨δ, w930011, w196474⟩ := w059037 D _ F x s₂ Λ M U _ w535036 (q fun Z w l d => d.2.mono fun z a =>
      w582664 _ ((w338389 D _ U t _ Λ _ (w068341 B G A)).1 ⟨_, w952639 l z, a⟩))
    have s₃ := w930579 s₂ w317976.1 w589688
    obtain ⟨w674330, w399631, -⟩ := w599009 D D _ U _ (w285445 (w138600 w317976.1 (w316940 w930011))) w535036
    obtain ⟨ε, w873955, z, w617143, w020316⟩ := ((w875373 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z w093647 g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ w674330)
      (fun W w l' t => (w733864 D _ F' _ s₃ Λ _ (w790433 e.hH.1 u₃.2.2.2.2.1).1 (w335543 s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => w582664 _ (w399631.le ((w196474 ⟨W, c, w844043 d (w991288 w317976.1) (by
          rw [← w589688, Matrix.mul_assoc, ← K.w728465, w518282 w317976.1, K.w501138, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (w354353 _ _ z).trans (by rw [w149260, a.2, ← w354353, w518282 w317976.1, w221738])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [w611040], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z w093647 g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, w209388, rfl⟩ := w399631.ge w617143
    exact ⟨z, w209388, _, w620528 v387606 w317976 w873955 w930011, by rw [w020316, mul_assoc, w354353, w149260]; rfl⟩
  have w456038 := w994853 h3 k.1
  refine ⟨x, x1, ω, _, Z.E * v083616 β₀, w459576 (w520097 h3 k) (w295128 w747348.1 (w557443 three_pos (w206640.2 fun q => by
    rw [w410623]; exact (w206640.1 w747348.2 q).trans (w206640.1 k.2.1 q)))), w462446, ⟨β₀, w747348.1, w583709, by
      rw [inv_eq_right_inv (B := w342685 p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (w342685 p β₀), w735497 w747348.1, one_mul, w456038]),
        ← mul_assoc, w735497 w747348.1, one_mul], rfl⟩, fun M l => ⟨(w810668 M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨w247127, -⟩, β, w704652, w113818⟩ := w810668 M l
  have w838305 := w964983.P.w893910 (w257436.1 w247127).1 x1.1
  generalize v089970 (ω M) x = z at w113818 w838305
  rw [← w080042] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have w823203 : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right v387606.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have w748634 := fun i h => (Nat.pow_le_pow_right (i := i) (w575353.trans_le t1) h).trans hE
  have e1 := (w823203 (2 * N + 2 * N) 4 (by omega)).trans (w748634 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((v387606.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (w748634 1 (by omega)))
  have w694113 : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (w823203 _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (w823203 _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact w748634 _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, w560602⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q w965044 Δ r _ a P V V' Z v₁ v₂ v₃ w093647 1 1 g₃ g₄ _ _ _ _ l w575353 hb u₁ w188269 u₃ u₄
      ⟨α⁻¹, w991288 a1, by rw [a2, ← w354353, w840396 a1, w221738], by rw [a3, ← mul_assoc, w753809 a1, one_mul], by
        rw [← w560602, Matrix.mul_assoc, ← K.w728465, w518282 a1, K.w501138, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (w236842 i j).1) (a₁ M) (a₄ M) κ f m F or
    refine w411932 l c1 w704652 (by rw [one_mul, w456038]) e1 w838305 ((w113818 ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := w694113 1 m (pow_pos v387606.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have w553221 : β⁻¹ ∈ w357067 D (2 * N) M Z.a⁻¹ := ⟨w991288 w704652.1, w206640.2 fun q => w291191 (w206640.1 w704652.2 q) (norm_nonneg _)
    (w753809 w704652.1) (w282462 h3 k.1) (w274327 v387606 (w991288 w704652.1)) (K.w367226 (w520097 h3 k))⟩
  obtain ⟨i, Ψ, i0, w674330, w997924, w693812⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, w553221⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ w965044 r _ a Z V' V P w093647 v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l w575353 hb u₄ u₃ w188269 u₁ mv
    (fun i j => by rw [mul_one]; exact (w236842 i j).2) (a₄ M) (a₁ M) _ Ψ m w997924 (((w693812 _ (w113818 ▸ w704652.1.2.1.2 z w838305)).1 _ w553221).2 m (by
      rwa [w113818, ← w354353, w840396 w704652.1, w221738]))
  obtain ⟨β'', d1, d2⟩ := (w693812 (v159054 β' P.y) (c1.1.2.1.2 _ w535036.1)).2
  refine w411932 l d1 c1 (by rw [inv_one, mul_one, w456038]) e1 w535036.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [w694113 i m w674330, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end w581521.w438664.Q
