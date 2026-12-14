import P.M51340
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open E291425 (v957260 w877358)
set_option maxHeartbeats 800000 in
theorem w978913 : w615485 := fun w448229 δ S f hf u => by
  have st := v791119 S hf
  have w842588 := w766155 S w448229 hf u
  choose θ hθ using fun j => v384309 (v402590 S j) fun A d a z => S.w831261.2 (((Germ.coe_eq.1 z).and (w842588 j d)).mono fun n x =>
    (x.2 _ (S.w812942 a n) x.1).trans (by rw [v623521.v888293, map_zero, w409565]))
  have hq : ∀ j A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ j (v099498 A B) = RatFunc.C (w656176 Φ (ev S j A / ev S j B)) :=
    fun j A B d a b => (hθ j A B d a b).trans (congrArg _ (Germ.coe_div _ _).symm)
  have hc : ∀ j c, θ j (algebraMap S.v760515 _ c) = RatFunc.C (w656176 Φ fun n => algebraMap w687479 Φ (w460362 (c : Q) n)) := fun j c => by
    rw [w150258, hθ j _ _ 0 (isHomogeneous_C _ _) (isHomogeneous_one _ _), map_one, div_one]; exact congrArg _ (w194685 S j c)
  obtain ⟨O, hO⟩ : ∃ O : IntermediateField S.v760515 (w196953 S.v760515), ∀ a, a ∈ O ↔ a ∈ w669257 S.v760515 ∧
      ∀ j, ∃ w ∈ w750059 fun n => S.m n j, RatFunc.C w = θ j a :=
    ⟨w669257 _ ⊓ (⨅ j, ((w750059 fun n => S.m n j).map RatFunc.C).comap (θ j)).toIntermediateField fun c => Subfield.mem_iInf.2
      fun j => ⟨_, w309441.2 fun _ => .of_forall fun n => by rw [w674568]; exact Nat.zero_le _, (hc j c).symm⟩,
      fun a => IntermediateField.mem_inf.trans (and_congr_right' Subfield.mem_iInf)⟩
  have w807418 : ∀ {a j} {w : ℕ → Φ}, a ∈ O → θ j a = RatFunc.C (w656176 Φ w) → ∀ c, ∀ᶠ n in w769829, c * v957260 w687479 (w n) ≤ S.m n j :=
    fun {a j w} m e => let ⟨_, x, y⟩ := ((hO a).1 m).2 j; w309441.1 (RatFunc.C_injective (y.trans e) ▸ x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : w196953 S.v760515 →+* w196953 S.v760515, ∀ A B, ρ (v099498 A B) = v099498 (f.pull A) (f.pull B) :=
    ⟨IsFractionRing.lift (g := (algebraMap _ _).comp f.pull.toRingHom) ((IsFractionRing.injective _ _).comp f.w338841),
      fun A B => by rw [v099498, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl⟩
  haveI : Nonempty (Φ →ₐ[w687479] Φ) := ⟨.id _ _⟩
  choose φ hφ using fun j => ((st j).mono fun n h => star (v494687 S n j) h.1).choice
  have x1 := isHomogeneous_X (σ := Fin 3) S.v760515
  have w417174 : ∀ j, ∀ᶠ n in w769829, ∀ i, ev S j (X i) n = aeval v594492 (S.ι n j i) := fun j => eventually_all.2 fun i =>
    (S.w223316 i).mono fun n h => by rw [ev, h, bind₁_X_right]
  have key : ∀ j, ∀ a ∈ w669257 S.v760515, ρ a ∈ w669257 S.v760515 ∧ ∃ w : ℕ → Φ, θ (j + 1) a = RatFunc.C (w656176 Φ w) ∧
      θ j (ρ a) = RatFunc.C (w656176 Φ fun n => φ j n (w n)) := fun j a m => by
    induction m using IntermediateField.adjoin_induction with
    | mem _ h =>
      obtain ⟨⟨i, l⟩, rfl⟩ := h
      rw [hρ, f.w081641, f.w081641]
      refine ⟨w353377 (f.hom i) (f.hom l), _, hq _ _ _ 1 (x1 i) (x1 l), (hq _ _ _ _ (f.hom i) (f.hom l)).trans
        (congrArg _ (Germ.coe_eq.2 ?_))⟩
      filter_upwards [w417174 (j + 1), hφ j, st j] with n a ⟨_, c, c0, b⟩ ⟨_, _, _, c', c1, k⟩
      have h := (S.v780494 n (j + 1)).hom.1
      rw [Pi.div_apply, Pi.div_apply, a, a, map_div₀, b _ _ (h i), b _ _ (h l), k, k, mul_div_mul_left _ _ (pow_ne_zero _ c0),
        map_mul, map_mul, mul_div_mul_left _ _ (by simpa using c1)]
      rfl
    | algebraMap c =>
      have : ρ (algebraMap S.v760515 _ c) = algebraMap S.v760515 _ c := by
        rw [w150258, hρ, map_one]; exact congrArg (v099498 · 1) (f.pull.commutes c)
      rw [this]
      exact ⟨algebraMap_mem _ c, _, hc _ c, (hc j c).trans (by simp only [AlgHom.commutes])⟩
    | add a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_add, RingHom.map_add, RingHom.map_add, p, p', q, q', ← RingHom.map_add RatFunc.C, ← RingHom.map_add RatFunc.C,
        ← (w656176 Φ).map_add, ← (w656176 Φ).map_add]
      exact ⟨add_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_add (φ j n) _ _).symm))⟩
    | mul a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_mul, RingHom.map_mul, RingHom.map_mul, p, p', q, q', ← RingHom.map_mul RatFunc.C, ← RingHom.map_mul RatFunc.C,
        ← (w656176 Φ).map_mul, ← (w656176 Φ).map_mul]
      exact ⟨mul_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_mul (φ j n) _ _).symm))⟩
    | inv a _ x =>
      obtain ⟨x, w, p, q⟩ := x
      rw [map_inv₀ ρ, map_inv₀, map_inv₀, p, q]
      exact ⟨inv_mem x, w⁻¹, (map_inv₀ _ _).symm.trans (congrArg _ (Germ.coe_inv w).symm), (map_inv₀ _ _).symm.trans
        (congrArg _ ((Germ.coe_inv _).symm.trans (congrArg (w656176 Φ) (funext fun n => (map_inv₀ (φ j n) _).symm))))⟩
  refine ⟨O, lt_of_le_not_ge (fun a m => ((hO a).1 m).1) fun l => ?_, fun a m al => (hO a).2 ⟨m, fun j => ?_⟩,
    fun A B m => ?_, fun r d A h s li i => (hO _).2 ⟨w353377 (h i).2.2 (h 0).2.2, fun j =>
      ⟨_, w309441.2 fun c => ?_, (hq j _ _ d (h i).2.2 (h 0).2.2).symm⟩⟩⟩
  · obtain ⟨n, a, b, c⟩ := ((w417174 0).and ((w842588 0 1).and (eventually_all.2 fun i =>
      w807418 (l (w353377 (x1 i) (x1 0))) (hq 0 _ _ 1 (x1 i) (x1 0)) 4))).exists
    have := (w162708 (S.v780494 n 0).hom.1 (S.v780494 n 0).nz).ge.trans (E291425.w263269 _ (j := 0) fun z => X_ne_zero 0
      (b _ (isHomogeneous_X _ 0) (by rwa [bind₁_X_right])))
    simp only [Pi.div_apply, a] at c
    rw [Fin.sum_univ_three] at this
    have p := le_mul_of_one_le_right (Nat.cast_nonneg (S.m n 0)) (show 1 ≤ E291425.ht w687479 v594492 from w405576)
    have := c 0; have := c 1; have := c 2; have := (S.v780494 n 0).v585129
    omega
  · obtain ⟨p, pm, e⟩ := al.isIntegral
    obtain ⟨-, w, a1, -⟩ := key (j - 1) a m
    rw [sub_add_cancel] at a1
    choose v v1 v2 using fun i : Fin (p.natDegree + 1) => ((hO _).1 (p.coeff i).2).2 j
    refine ⟨_, w430526 v1 (RatFunc.C_injective (by
      rw [v2, Fin.val_last, pm.coeff_natDegree, RingHom.map_one]; exact (θ j).map_one))
      (RatFunc.C_injective ?_), a1.symm⟩
    have e := (Polynomial.hom_eval₂ p _ (θ j) a).symm.trans ((congrArg (θ j) e).trans (θ j).map_zero)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at e
    rw [map_sum, RingHom.map_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [RingHom.map_mul, RingHom.map_pow, v2, a1]; rfl
  · rw [← hρ]
    refine (hO _).2 ⟨(key 0 _ ((hO _).1 m).1).1, fun j => ?_⟩
    obtain ⟨-, w, a1, a2⟩ := key j _ ((hO _).1 m).1
    refine ⟨_, w309441.2 fun c => ?_, a2.symm⟩
    filter_upwards [w807418 m a1 (c * δ), hφ j, st j] with n x ⟨y, _⟩ ⟨_, _, z, _⟩
    rw [y]
    exact Nat.le_of_mul_le_mul_left (c := δ) (by nlinarith [Nat.mul_le_mul_left (v676901 S n j) x]) (two_pos.trans_le S.two)
  · obtain ⟨K, w221899⟩ := w696884 r (Nat.pos_of_ne_zero (by rintro rfl; exact (h 0).2.1 (by simpa using s)))
    choose T t1 t2 using fun i => (h i).1 j ((r + 1) * (2 * (c * K)))
    have z : ∀ i, ∀ᶠ n in w769829, ∀ a : w047994, eval a.rep (bind₁ (S.ι n j) (S.v888293 n (A i))) = 0 → a ∈ T i n := fun i => w418405 fun x => by
      by_cases e : aeval (S.p j (x : Germ w769829 w047994)) (A i) = 0
      · exact ((t2 i _ e).and (w146438 x)).mono fun n y _ => (congrArg (· ∈ T i n) y.2).mp y.1
      · exact ((w709680 (mt (w044465 S).2 e)).and (w146438 x)).mono fun n y w =>
          (y.1 (by rwa [show v921748.at (x : Germ w769829 w047994) n = x n from y.2])).elim
    have s0 : w656176 Φ (∑ i, ev S j (A i)) = w656176 Φ 0 := by
      rw [map_sum, map_zero]; exact (map_sum (v402590 S j) A _).symm.trans (by rw [s, map_zero])
    filter_upwards [eventually_all.2 t1, eventually_all.2 z, Germ.coe_eq.1 s0, w158772 S li, w842588 j d,
      w641148 S hf u j (2 * (c * K))] with n a b e l k w
    have := w221899 (fun i => bind₁ (S.ι n j) (S.v888293 n (A i))) _ (Finset.univ.biUnion fun i => T i n)
      (fun i => (S.w812942 (h i).2.2 n).aeval _ (S.v780494 n j).hom.1) ((Finset.sum_apply n _ fun i => ev S j (A i)).symm.trans e)
      (Fintype.linearIndependent_iff.2 fun g y => congrFun (l g (k _ (.sum _ _ _ fun i _ => (S.w812942 (h _).2.2 n).C_mul _)
        (by simpa only [map_sum, map_mul, bind₁_C_right, aeval_C, Algebra.smul_def] using y))))
      (fun i x y => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, b i x y⟩) i
    have q := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => a i
    rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at q
    have q := (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans (Nat.le_of_mul_le_mul_left q r.succ_pos)
    exact (Nat.mul_le_mul_left c this).trans (by nlinarith)

end w901613.w546555.U
