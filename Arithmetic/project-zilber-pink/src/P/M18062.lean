import P.M95547
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem w702876 {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem w667671 {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have w042049 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) w042049),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) w042049⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace w704127
variable {S : w334845} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : w704127 S O C X}
theorem v364617.w766799 (hD : D.v364617) (δ : D.w132905) (h : ∀ o b, δ (D.w131897 δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.v413562 δ χ = δ (D.v231836 δ (D.v714144 χ c)) - ∑ o, D.e χ o * D.w043171 δ o (c o) := by
  rw [hD.w331337 δ χ hc, map_add, map_sum, v413562]
  simp only [w793675, hD.w367541 δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem v364617.w789401 (hD : D.v364617) [Nonempty C] (h0 : v019152) (w730566 : w661951) {ρ : ℕ} (w592256 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.w132905) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (w513829 : ∀ i j, D.w131897 (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (w976298 : ∀ o b, D.w131897 (δ z) o b ∈ D.k₀) (χ : X) :
    D.v413562 (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, w721260 S (D.v714144 χ c) ∈ D.K := fun c => w985314 (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have w293545 : ∀ c, D.v231836 (δ z) (D.v714144 χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (w293545 c)
  have hφ' : ∀ c, w721260 S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ w293545 c
  obtain ⟨d, ω, hd, hω⟩ := hD.v302180 δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => w258759 (P c)
  let w281531 : (O → C) → w492462 S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => w500984 D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → w721260 S (w281531 c) = D.v413562 (δ z) χ := fun c hc => by
    rw [hD.w766799 _ (fun o b => w484959 _ (w976298 o b)) χ hc, map_add, hd, w124476, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, w043171, ← funext (hω z o), ← w721746 (w721260 S) w922077]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 w730566 w592256 δ hφ' hd hω
    (Sum.elim (fun p : O × _ => w500984 D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact w673593 (fun z => w721260 S z ∈ D.k₀) hD.w220534.1 (fun c => ⟨hD.w220534.2 c, inv_mem (hD.w220534.2 c)⟩)
          (fun b => (hω z o b).symm ▸ w976298 o b) hD.w220534.2 i
      · exact ((w721260 S).map_rat_algebraMap q.1).symm ▸ w589352 q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (w281531 D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → w281531 D.c₀ m = w281531 c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => w450545.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.v714144 χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => w450545.1 (by rw [hφ, map_mul, w922077, hd]; rfl)
  have w694113 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : w492462 S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => w450545.1 (by rw [hω, w513829, apply_ite (w721260 S), map_one, map_zero])
  filter_upwards [e1, e2, w694113] with m e1 e2 w694113
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, w691908 v (fun i o e => ω i o e m) (D.w002935 φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((w694113 j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := w702876 v H h1 z (h1 z)
  have a2 := w702876 v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := w702876 v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have w560602 := hn c (S.k m) v E
    (fun p : O × _ => w500984 D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => w673593 (fun z : w492462 S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨w747348, w583709, w462446⟩ := w667671 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 w560602 (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans w462446⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add w747348 ((congrArg v (w124476 (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans w583709)

theorem v364617.w204339 (hD : D.v364617) [Nonempty C] (h0 : v019152) (w730566 : w661951) {ρ : ℕ} (w592256 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.w132905) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (w976298 : ∀ p i, Ω p i = D.w131897 (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.v231836 (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.v302180 δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, w630743⟩ := hD.w630743
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → w492462 S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.v714144 χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      w721260 S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI w713276 c hc => by
    have r1 : ∀ p, (fun i => w721260 S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (w976298 p i).symm
    refine ((w721260 S).map_det _).trans (w291956 ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => w721260 S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) w713276)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => w721260 S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((w721260 S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : w721260 S (rr c (.inr χ) i) = D.v231836 (δ i) (D.v714144 χ c) := (map_mul _ _ _).trans (by rw [w922077, hd]; rfl)
          rw [Pi.sub_apply, e, hD.w331337 _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w976298, v231836, w630743, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases w570428 : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [w570428, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have w456038 := key I (fun j => (h j).1.2) n1
  have w475049 := key I' (fun j => (h j).2.2) w570428
  rw [← w456038 _ c0, ← w475049 _ c0]
  refine hD.use h0 w730566 w592256 δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [w895977.1 ((w475049 _ c0).trans_ne w570428),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => w450545.1 ((w456038 _ c0).trans (w456038 c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => w450545.1 ((w475049 _ c0).trans (w475049 c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem v364617.v537254 (hD : D.v364617) [Nonempty C] (h0 : v019152) (w730566 : w661951) (w290733 : w590347) :
    ∃ δ : D.w132905, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.w131897 δ o b) = 0) ∧ ∀ χ, δ (D.v413562 δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := v072991 (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, w271445, w630743⟩ := hD.w630743
  obtain ⟨Ω, w976298⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.w131897 (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.v231836 (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w246440, hcb⟩ : ∃ w246440 : (Fin ρ → S.G) → D.w132905, ∀ x a, w246440 x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => w264436 x δ⟩
  have w802905 : ∀ x o b, D.w131897 (w246440 x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [w131897, hcb, dotProduct, w976298, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have w538570 : ∀ x χ, D.v231836 (w246440 x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [v231836, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, w246440 x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have w179563 : ∀ δ : D.w132905, (∀ o b, D.w131897 δ o b = 0) → ∀ o c, δ (w721260 S (D.x o c)) = 0 := fun δ h o c => by
    simp only [w630743, h, mul_zero, Finset.sum_const_zero]
  have w413218 : ∀ δ : D.w132905, (∀ o c, δ (w721260 S (D.x o c)) = 0) → ∀ o b, D.w131897 δ o b = 0 := fun δ h o b => by
    simp only [w131897, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact w179563 _ (fun o b => (w802905 x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((w538570 x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (w895977.2 (.of_forall (hD.w730204 χ))))
  obtain ⟨x, x0, x1, w838305⟩ | ⟨Y, J, w223984, y2⟩ := w290733 S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.w204339 h0 w730566 tr δ hK w976298 hL)
  · have a1 : ∀ o b, D.w131897 (w246440 x) o b = 0 := fun o b => (w802905 x o b).trans (x1 _)
    refine ⟨w246440 x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [v413562, w538570, w484959 _ (w838305 χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [w793675, w043171, v407508 _ _ (w673593 (fun z => w246440 x z = 0) (w484959 _ hD.w220534.1)
      (fun c => ⟨w484959 _ (hD.w220534.2 c), w484959 _ (inv_mem (hD.w220534.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [w971875, Derivation.leibniz_div, w179563 _ a1, w179563 _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => w484959 _ (w589352 q), mul_zero]
  · have a1 : ∀ i o b, D.w131897 (w246440 fun j => Y j i) o b ∈ D.k₀ := fun i o b => (w802905 _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.w131897 (w246440 fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (w802905 _ _ _).trans (congrFun (congrFun w223984 j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => w333840 D.K (fun (p : O × C) i => δ i (w721260 S (D.x p.1 p.2)))
      (fun p i => hK i _ (w809505 (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (w802905 x _ _).symm.trans (w413218 _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 w223984, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, w630743]
        exact sum_mem fun b _ => mul_mem (w271445 _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨w246440 fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => w484959 _ (a1 _ o b), fun χ => w484959 _
      (hD.w789401 h0 w730566 tr (fun i => w246440 fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [w413218 _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end w704127

end w228282.w642562.w231710
