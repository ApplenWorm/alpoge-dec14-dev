import P.M70892

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v083616 v088177)
open w397618 (w340002 w534253 w057085)
open v783488.w851393 (w959996)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n N : ℕ} {c : v405338 μ n} {y : w295602 D.n ℝ}
local notation "w243174" => algebraMap ℂ (w018474.M μ)

theorem v918387 (w636601 : w078078) (r : c.w799124 y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ w176945 D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.w933120 y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, w747348, w583709, w462446, w810668⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite w810668
  have := Fintype.ofFinite s
  have w219224 := fun x => (((w636601 D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((w219224 x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (w462446 ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (w219224 x).2 ((k x).1 h) _ _ (w747348 p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) w810668).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp w810668 q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, w583709 m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem w612996 {F : Type} [Field F] {s : Fin N → w427199 N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = v654344 s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, w133153]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [w605519, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, w343292, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (v654344 _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : w581521.N.w722121) (w109143 : w581521.N.w781405) (va : w026662) (w636601 : w078078) (w425014 : w275580) : w802107 :=
    fun T D o m K μ ψ n a c x L w265582 hc w510753 w273546 hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := w510753 x w273546
  have hy := r.1
  have w271445 := (w636601 D K μ n c).1
  have w648164 := fun y r => ((w636601 D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := v918387 w636601 r rk k
  obtain ⟨X, hX⟩ := v453422 rk
  obtain ⟨𝓔, w608516⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.w799124 y → w445168 μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => w608516 ▸ ⟨w616247 r _ _ j, rfl⟩
  have w349351 : ∀ j, w176945 D ((1 - X * E₀ : w427199 D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : w427199 D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have w949345 : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => w271445 _ (w349351 j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := w608516 ▸ Matrix.ext fun i => congrFun (w949345 _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := v453422 v1
    have := e0.mul hy ((w445168.const hy X).mul hy (w445168.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (w445168.const hy X)).v308409 hy d
  have w679729 := (w445168.const hy X).mul hy gi
  have w223984 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w253539 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), w949345]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at w679729 w223984 y2
  generalize X * (V * X)⁻¹ = Y₀ at w679729 w253539
  have un : ∀ {p q : w295602 s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, w223984, vecMul_one] using congrArg (· ᵥ* Y) h
  have w316179 : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have w824653 : ∀ u e, ∃ ρ : w295602 s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, w586492⟩, h⟩ := v891008 w265582 hL (c.row u e ᵥ* Y) fun j =>
      ⟨(w820043.v580090 hy (fun k => ⟨w616247 r u e k, rfl⟩) fun k => w679729 k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := w435883 (c := c) (w653165 γ) q fun b => (hc b).1 ▸ w186416 w265582 va p q (w127661 a w273546 b).choose_spec
        have w355535 : 𝓔.map π * (v083616 (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := w608516 ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ w355535.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := w425014 T D o m K μ ψ n a c x L w265582 hc w510753 w273546 hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (w608516 ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, w996258 w265582 hL va _ w586492⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => w586492 (z ▸ (w820043.v665726 hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, w608516, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using w824653
  obtain ⟨S, hS⟩ := e721402 (μ := μ) hy
  have nb := w309294 r
  have w374330 : ∀ y, c.w799124 y → ∀ x, D.v132842 y *ᵥ x = x → c.w933120 y 1 x := fun y r x e =>
    (w648164 y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have w119547 : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have w597002 := w964983.P.w171605 ch w109143 hy
    have w093005 : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((w964983.P.E D (o.pr x))⁻¹ * D.v132842 (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => w644857 hy (nb.mono fun y r => ⟨_, w820043.v580090 r.1 (fun k => ⟨w616247 r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (w820043 μ y 0) (w374330 y r _ (funext fun k => congrFun (congrFun (show D.v132842 y *
          (w964983.P.E D y * ((w964983.P.E D (o.pr x))⁻¹ * D.v132842 (o.pr x) * Y₀)) = w964983.P.E D y * ((w964983.P.E D (o.pr x))⁻¹ * D.v132842 (o.pr x) * Y₀) by
            rw [← w597002.b, Matrix.mul_assoc (D.v132842 D.y₀), ← Matrix.mul_assoc (w964983.P.E D y), ← Matrix.mul_assoc (D.v132842 y),
              (w964983.P.w171605 ch w109143 r.1).a]) k) i) u e l)).mpr (w820043.v665726 r.1)⟩)
    have w952840 := e0.mul hy ((hS _ hy).mul hy (.const hy ((w964983.P.E D (o.pr x))⁻¹ * D.v132842 (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ w597002.u, ← Matrix.mul_assoc _⁻¹] at w952840
    generalize S * ((w964983.P.E D (o.pr x))⁻¹ * D.v132842 (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at w093005 w952840
    have q : w445168 μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : w427199 s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact w445168.v122109 hy j i
      have := (w648164 _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ w253539 :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (w409315 r (w j) (b j) _).2.symm.trans ((congrArg _ ((w737934 c _ _ _).symm.trans (w271445 _ this _ _))).trans (w820043.v665726 hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← w253539]
      subst hV
      exact (congrArg (w820043 μ _ _) this).mpr (w952840 j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.v308409 hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ w093005 u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from w608516 ▸ w093005 _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • v337716 D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    w644857 hy (nb.mono fun y r => ⟨_, w820043.v580090 r.1 (fun k => ⟨w616247 r u e k, rfl⟩) fun k =>
      w820043.v580090 r.1 (hS y r.1 k) fun j => w820043.const r.1 _, by
        have t := w374330 y r _ (w964983.P.w667821 ch w109143 r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change w820043 μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ w964983.P.E D y *ᵥ (-I • v337716 D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(w648164 y r _).1.2 (by simp [v783488.w851393.w243478, show D.w046811 y *ᵥ v337716 y = 0 from funext fun k =>
            CharZero.eq_neg_self_iff.1 (congrFun (w605519 (v337716 y) (v337716 y)) k)]) [] e le_rfl]
          simpa using w820043.v665726 r.1
        | [i], _ =>
          rw [((w636601 D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (w820043.v122109 r.1).v480196 r.1
          · simpa [t] using w820043.v665726 r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : w295602 s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, w608516]; rfl))
      · simp [w119547 u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x w273546 i _ _ ((hL _).1 f.2).choose_spec)
  let w444354 : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have w128438 : ∀ i f, φ (w444354 i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have w544493 : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) w608516).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have w059037 : ∀ u e, ∃ t : w427199 s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.w059037 (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, w737934, Matrix.sub_apply, mul_apply, transpose_apply, v405338.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (w444354 i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [w130238, transpose_map, w544493] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (w444354 i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => w128438 _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, w737934]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => w059037 (w i) (b i)
  let P : w544874 L s.N n := ⟨fun b => ⟨_, (hL _).2 (w127661 a w273546 b)⟩, w444354, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := w818450 fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [w608516]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, v654344, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, w128438 i, hρ [] i, w544493 i⟩, w962307 w223984, lm⟩
  have w394990 : ∀ u e, φ ∘ P.w324956 u e = φ ∘ ρ u e := fun u e => un ((w474364 re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.w324956 (w i) (b i) = Pi.single i 1 := fun i => un (by rw [w474364 re, single_one_vecMul, w608516]; rfl)
  let P' : w544874 μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.w938593 φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (w128438 i f).symm⟩⟩
  refine ⟨P, 𝓔, w373497 up inj ⟨fun i j => ⟨c.dt i j, w406122 c i j⟩, w612996 w223984 lm, ?_, fun i j => w316179 ?_, fun i j => w316179 ?_,
    fun i e => by rw [← w028621 up, w394990]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (w028621 up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, w223984, one_mulVec]
    obtain ⟨g1, g2, -⟩ := w956829 c w109143 w636601 (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : v654344 P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, w223984, one_mulVec]; rfl
    refine ⟨w316179 ?_, w316179 (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, w608516]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * v654344 P'.c (𝓔 *ᵥ Pi.single p 1) - v654344 P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = v654344 (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + v654344 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => w316179 (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [w130238, w850367, w544874.ad, v654344, w241057, w544493] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], w611040,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (v654344 _ _), mulVec_mulVec, ← w544493, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * v654344 P'.c (𝓔 *ᵥ z) - v654344 P'.c (𝓔 *ᵥ z) * P'.Γ i =
        v654344 (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + v654344 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [w423593, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, w223984, one_mulVec, w133153, w133153, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => w406122 c i j _
    simp only [w544493, w130238, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end w581521.w704916.P
