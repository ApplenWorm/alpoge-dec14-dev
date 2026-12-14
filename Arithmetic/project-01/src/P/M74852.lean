import P.M56622
import P.M73263
import P.M33616

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.T
open w901613.K
open E291425 (w687479 w042895)
open MvPolynomial hiding funext
open Matrix hiding map
open w901613.w885523 (w231743 w366016 w277387 w453472)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem w668408.v409239 {v : AbsoluteValue L ℝ} {w : ℝ} (h : w668408 v w) (x y : v954643 L 1) :
    v (v409239 x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [w901613.T.v409239, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem w536123 (y : Fin M × Fin 4 → v954643 w687479 1) (w253539 : ∀ p, y p ≠ 0) (h : ∀ p, v156560 (y p) ≤ H) :
    v156560 ![∏ j, v409239 (y (j, 0)) (y (j, 2)) * v409239 (y (j, 1)) (y (j, 3)),
      ∏ j, v409239 (y (j, 0)) (y (j, 3)) * v409239 (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := w901613.X.w597161 (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → v954643 L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := v650697 ![∏ l, v409239 (x (l, 0)) (x (l, 2)) * v409239 (x (l, 1)) (x (l, 3)),
      ∏ l, v409239 (x (l, 0)) (x (l, 3)) * v409239 (x (l, 1)) (x (l, 2))] x
    (fun p z => w253539 p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 w560602 : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u w560602)) →
          v (∏ l, v409239 (x (l, a1)) (x (l, a2)) * v409239 (x (l, a3)) (x (l, w560602))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.v409239 _ _) (a.v409239 _ _) (v.nonneg _) ((v.nonneg _).trans (a.v409239 _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg v156560 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((w901613.X.w787510 j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [v409239]
  · simp [v409239]
  · rw [Nat.cast_one, one_mul]
    exact (w901613.X.w787510 j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem w129254 {A B : v514832 w687479 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → v156560 r ≤ H) {t t' : v954643 w687479 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : v156560 t ≤ H)
    (ht' : v156560 t' ≤ H) : v156560 ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (w901613.X.w652942 t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : w687479), 0] = algebraMap ℚ w687479 ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), w901613.X.w787510]
    refine (w895634 (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [w783478, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : v514832 w687479 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : w687479) (r : Fin M → v954643 w687479 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, v409239 t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, v409239 t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [v409239, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [v409239]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, w575353, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (w536123 (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← w901613.X.w341964 _ z, ← w901613.X.w341964 ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg v156560 (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, v409239 t (r' j) * v409239 t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, v409239 t (r j) * v409239 t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (w575353 j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (w575353 j).2 _)]

theorem w633471 (F : v838904 K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.v480059 l).F i) = ((F.map s).v480059 l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem w609940 (F : v838904 K N e) (h : 2 ≤ e) : w885523.v838904 e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.w928304 n (funext a)⟩
theorem w934479 [Infinite K] (g : GL (Fin (N + 1)) K) {q : v514832 K N} (h : Prime q) : Prime (bind₁ (v838904.v957874 g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (v838904.v957874 v).F).comp (bind₁ (v838904.v957874 u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, v838904.w339930, v838904.w339930, v838904.w760741, v838904.w760741, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def v468098 (k₀ : Subfield L) (g : GL (Fin 3) L) (p : v954643 L 2 → Prop) : Prop :=
  ∃ G : v514832 k₀ 2, w042895 G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem w669342 : v468098 k₀ g fun _ => False :=
  ⟨1, (w042895.w647353 (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem v468098.v458903 {p q : v954643 L 2 → Prop} : v468098 k₀ g p → v468098 k₀ g q → v468098 k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem w926632 (den : w277387) (w443008 : w453472) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : w366016 k₀)
    (f : E291425.v838904 K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : v954643 L 2) a b, b < a → f.v987712^[a] y = f.v987712^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : v514832 K 2) (w160042 : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, w546555.w949109 f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, v468098 k₀ g p ∧ (∀ y, p y → p (f.v987712 y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : v838904 L 2 f.d, Φ.v089970 = f.v987712 := ⟨v838904.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.w585018 n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : v954643 L 2) a b, b < a → Φ.v089970^[a] y = Φ.v089970^[b] y →
      ∃ (u : L) (x : v954643 k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).v478784 k₀.subtype (w023851.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, w085426, e, z⟩ := den L _ _ _ (w609940 Φ d2) _ ((v838904.v957874 g).w346953 one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, w575353, hx⟩ := h' y a b w085426 e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.v089970 y) a b w085426 (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← v838904.w791188 Φ g g, hx, v838904.w744018] at hx'
    exact z (by rw [v838904.w339930, v838904.w760741, hx, v565175 (u.map _), w011741, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ w575353)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).v089970 (g.1 *ᵥ y) = t • g.1 *ᵥ f.v987712 y := fun y => funext fun i => by
    rw [← hΦ, ← v838904.w791188 Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, v468098 k₀ g p → ∀ n, v468098 k₀ g fun y => ∃ i < n, p (f.v987712^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using w669342
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.v458903 ⟨bind₁ F.F G, (w042895.w647353 (b.2.aeval _ F.hom) (F.w346953 f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.v987712 y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        v838904.w339930, hF, v565175 (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).v089970^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.v987712^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, v838904.w744018, hF, smul_smul]⟩
  have ev : ∀ y (q : v514832 K 2), eval (g.1 *ᵥ y) (bind₁ (v838904.v957874 g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [v838904.w339930, v838904.w760741, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (w160042 rfl).elim
  | h₂ A u => exact ⟨_, w669342, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, w042049⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨w087246, w105579, l, w702372, s, w358612⟩, s', w862949⟩ := hA E pE (dvd_mul_right _ _)
    have w269440 : ∀ n (x s : v514832 K 2), (f.pow n).pull q = x * s → ∀ y : v954643 L 2,
        aeval (f.v987712^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.w529610, ← E291425.v838904.w506261, e, map_mul]
    have u : (bind₁ (v838904.v957874 g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (w105579.2.map (algebraMap K L)).aeval _ (v838904.v957874 g⁻¹).hom
    have v := w934479 g⁻¹ (w955610.w288298.w143776 (L := L) w087246.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, w575353, hr⟩ := w443008 L _ k₀ _ c v (.inr ⟨_, _, w609940 ((F.map k₀.subtype).v480059 l)
      (d2.trans (Nat.le_self_pow w702372.ne' _)), fun i α => by rw [← w633471, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (v838904.v957874 g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [v838904.w339930, v838904.w030919, hw, v565175 u, ev, w269440 _ _ _ w358612,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (v838904.v957874 g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (w042895.w647353 (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero w575353 v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right w575353]⟩ (m + l)).v458903 p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 w702372
        exact ⟨l, by omega, (w269440 _ _ _ w358612 y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (w269440 _ _ _ w862949 y).trans (mul_eq_zero_of_left z _)⟩) (w042049 y)

end w901613.T
