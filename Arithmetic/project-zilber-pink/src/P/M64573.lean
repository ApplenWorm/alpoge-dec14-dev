import P.M22458
import P.M09467
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem w352326 {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, w962158 q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, w039603.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem w962158.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : w962158 D α) (h' : w962158 D β) : w962158 D (α + β) := by
  simpa using h.v121055 h'.v480196
theorem w962158.w601501 {a b : ℕ} {p q : w228282.w772616 g r ℚ} (h : w962158 a p) (h' : w962158 b q) : w962158 (a * b) (w176804 ℚ p q) :=
  (((h'.v159054.mul w525565).mul h).v375454 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).v121055
    (((h.v159054.mul w525565).mul h').v375454 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem w962158.trace {a : ℕ} {Y : w599178 r ℚ} (h : w962158 a Y) (χ : w599178 r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (w099437 (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem w880168 {K : Type} [Field K] [CharZero K] (p q : w228282.w772616 g r ℚ) : w292559 K (w176804 ℚ p q) = w176804 K (w292559 K p) (w292559 K q) :=
  w579477 (Rat.castHom K) p q

theorem w976292 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u} (mm : w219914 σ T T' u) {𝔨 B L} (t : w279396 𝔨 B L)
    (ad : w228282.w668408 (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ w409063 D P w) (hP : ∀ N : ℕ, 0 < N → w527224.w385141 N (w236842 (Fin r) (w769232 (u N)) * P - P' * w236842 (Fin r) (w769232 (u N))))
    (w109557 : 0 < D) : (∀ χ : w599178 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, w409063 D P' x → w409063 D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * w176804 ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, v602622 (c : ℚ) 0 v X ∈ w240665 ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : w228282.w772616 g r ℚ) (n : w599178 r ℚ), w962158 1 b ∧ w962158 1 z ∧ w962158 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - v644959 (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : w599178 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + w176804 ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := w095186 E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N w314287 => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := w352326 x
    obtain ⟨b, w277002, y', w445233⟩ := w352326 y
    have z : ψ (χ * w894888 (v644959 P' x') (v644959 P' y')).trace = 0 :=
      w356271 fun N w314287 => ((k N w314287).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [w099437, w579477, w629108, w629108, show x'.map ψ = _ from ex, show y'.map ψ = _ from w445233, map_smul, map_smul,
      w423749.1 hx, w423749.1 hy] at z
    change (_ * w176804 ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', w277002.ne',
      w109557.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := w352326 v
  obtain ⟨a', ha'⟩ := w352326 X
  obtain ⟨q0, V, w951878⟩ := ha.up ha'.1
  obtain ⟨-, X', w417174⟩ := ha'.v375454 q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 w951878 w417174
  replace w951878 : V.map ψ = _ := w951878
  replace w417174 : X'.map ψ = _ := w417174
  have w087246 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 w314287)
  obtain ⟨w456038, w475049⟩ := k (q * c) V X' (by
    have := (w240665 ⊥ T').smul_mem (q : ℚ) h
    rw [w651891 _ _ _ _ _ E.w222759.1, smul_zero] at this
    rwa [show v886128 (w683803 _ V X') = v602622 _ 0 _ _ from w591110 ψ _ V X', w951878, w417174, qc])
  choose z hz using w456038
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, w962158.int _, w962158.int _, w962158.int _, smul_right_injective _ w087246 ?_,
    fun χ h => (w475049 χ h).imp fun s e => mul_left_cancel₀ w087246 ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), w751629, w951878, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), w751629, w629108, e1, w751629, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this w951878 w417174 qc
    rw [w099437, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), w751629, w579477, w951878, w417174, qc] at this
    change (_ * (_ + w176804 ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem w350296 {b v w z b₁ v₁ : w228282.w772616 g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : w599178 r ℚ) :
    S + w176804 ℚ v w = (S + w176804 ℚ v b - n) + (n + x • w176804 ℚ (y • v) z - w176804 ℚ w b₁) - w176804 ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem w746773 {p w v₁ : w228282.w772616 g r ℚ} {s X c : w599178 r ℚ} {v : w228282.w772616 g r ℝ} (e : -p - v₁ = w)
    (w417174 : -((2 : ℚ) • s) + w176804 ℚ (-p) w = X) : v708981 (w343542 (-c) + (2 : ℝ)⁻¹ • w176804 ℝ (w292559 ℝ (-w)) v) =
      v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 p) v) + v708981 (w292559 ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • w176804 ℝ (w292559 ℝ v₁) (v + w292559 ℝ (-w))) := by
  have w571971 : ∀ {m n : Type} (a : Matrix m n ℚ), w292559 ℝ (-a) = -w292559 ℝ a := fun a => by ext; simp
  rw [v708981, v708981, v708981, ← Matrix.map_add _ ofReal_add, ← w417174, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change w292559 ℝ _ + _ = w292559 ℝ s + _ • w176804 ℝ (w292559 ℝ p) _ + _
  simp only [w642562.G.w230349, w642562.G.w683034, w642562.G.w416185, w880168, w571971, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, w419177, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem w647559 : w250451 := by
  intro E hO hR hS hK g r
  obtain ⟨w752463, hO⟩ := hO r
  obtain ⟨w229224, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have w747348 := w527224.w456837.w497977.v011996.pow w229224
  have w583709 := ((w527224.w456837.w497977.const 2).mul (w527224.w456837.w497977.v011996.pow w752463)).mul (w747348.mul w747348)
  obtain ⟨c, hc⟩ := ((((w527224.w456837.w497977.const 2).mul w583709).mul w583709).add ((w747348.add (w527224.w456837.w497977.const 2)).pow cS)).add w527224.w456837.w497977.v011996
  clear w747348 w583709
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, w743280, w399601, w605206⟩ := E.w222759
  obtain ⟨D₀, χ, w657787, w041790, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, w957154, pj, hB⟩ := hR (v918804 T) mm.src.2 B Y t.2.2.1 fun w h => w983115 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (w343542 w)) _ (fun a x => by
      have := w756336 (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [w642562.G.w838420] at this) _ (((w605206 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, w395336, B', w653472, st, s1, s2, hB'⟩ := hS (v918804 T') mm.tgt.2 D P' pj'
  obtain ⟨w617143, k⟩ := w976292 E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w657787.ne'
  have hq : ∀ X : w599178 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => w230034 (K := ℚ) (ho ℚ X x)
  have w824653 : ∀ X : w599178 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have w419095 : ∀ a b : w228282.w772616 g r ℚ, (w176804 ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, w409063 D P' a → w409063 D P' b → w176804 ℚ a b ∈ L := fun a b x y =>
    w824653 _ (w419095 a b) fun i j => w617143 _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, w080042⟩ : ∃ pr : w228282.w772616 g r ℚ →ₗ[ℚ] w228282.w772616 g r ℚ, (∀ w, w409063 D P' (pr w)) ∧
      (∀ w, v644959 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, w962158 1 w → w962158 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • v644959 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact w455135 pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, v644959 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact w629108 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (w605206 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, w089991⟩ := w828416 E (one_mem _) p hs mm.tgt
  have w391106 := (w399601 g r _ (w679962 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : v460876 g ℚ) = 1 from w642562.G.w911321, Matrix.one_mul] at v1 w089991
  generalize w913766 (v453658 1 p s) T' = T₁ at hw n₁ v1 w089991 w391106
  have a₁ := ((w743280 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (w605206 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, w573381, hss⟩ := ((w605206 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, v602622 (c : ℚ) 0 (v + (c : ℚ) • p) (X + w176804 ℚ p v + (2 * c : ℚ) • s) ∈ w228282.v804134 T₁ →
      v602622 (c : ℚ) 0 v X ∈ w240665 ⊥ T' := fun c v X h => (w391106 _).2 (by
    rw [w580742 E (one_mem _) p hs c w642562.G.w770359]
    simpa [w968964, w240665] using le_sup_left (b := v482476 g ⊥) h)
  have w918499 : v527400 (w228282.v804134 T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (v886128 γ.1)) := fun v h => (hB' v).2 (w423749.2
    (sub_eq_zero.1 (Matrix.ext fun i j => w356271 fun N w314287 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-w176804 ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((w048193 E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N w314287
      obtain ⟨x, hx⟩ := (w039603.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : v638756 (w228282.v804134 T₁) ≤ L := fun S h => w824653 S (t₁.2.1 S h) fun i j => w356271 fun N w314287 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((w048193 E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N w314287
    simpa using e _ (hχ i j).2.2.2
  have w586492 := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [w419177, v599993] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at w586492
  obtain ⟨w, w784294⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have w821038 : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← w784294, map_sub]; abel
  have w080424 : w962158 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := w586492 1 one_pos
    have := ((hb.v375454 pj.1 (one_dvd _)).v121055 (w080042 b hb)).add ((hz.v964276 pj.1).v375454 pj.1 (by simp))
    nth_rewrite 1 [w821038 b z 1 e] at this
    simpa using this
  have w026565 := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, w417174⟩ : ∃ X, -((2 : ℚ) • s) + w176804 ℚ (-p) w = X := ⟨_, rfl⟩
  have w686601 : X.IsSymm := w417174 ▸ (hs.smul _).neg.add (w419095 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have w347587 : w962158 (D * D) Ω := eΩ ▸ w039603.2 ⟨w026565, fun i j => by
    obtain ⟨q, q0, V, w951878⟩ := w352326 (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := w586492 q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.v375454 w026565 (one_dvd _)).add ((((w962158.int V).w601501 hz).v964276 pj.1).v375454 w026565 (by simp))).v121055
      (w080424.w601501 (w080042 b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + w176804 ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • w176804 ℚ (V.map Int.cast) z - w176804 ℚ w (pr b)) -
        w176804 ℚ (pr (-p)) (pr b) := by
      rw [← w417174, w951878]
      exact w350296 (w821038 b z q e) w784294 _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, w617143 _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, w685942, w382967⟩ : ∃ c₀ : w599178 r ℚ, c₀.IsSymm ∧ w962158 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      w347587.v964276 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X w686601)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have w482921 := ((E.fr.hL2 g).2.1 γ).1
  have w482001 := SymplecticGroup.mem_iff'.1 w482921
  have w881442 : w279396 w395336 B' L := ⟨w653472.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det w482921)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det w482921)] at y ⊢
    change w894888 _ _ ∈ L
    rw [w850252 (w482001.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, w033705⟩ := w828416 E w482921 (v886128 γ.1 * -w) sc.neg mm.tgt
  have w253539 : w340883 T' + w292559 ℝ (-w) ∈ w821985 ℝ (B'.comap (mulLeftLinearMap _ ℚ (v886128 γ.1))) := by
    have := add_mem (w414560 w918499 w573381) (w756336 (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show w343542 p = w292559 ℝ p from rfl, ← w642562.G.w683034, show p + pr (-p) = -w by rw [← w784294]; abel] at this
  have w087246 : w343542 (v886128 γ.1 * -w) = toR (v886128 γ.1) * w292559 ℝ (-w) := w642562.G.w838420 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, w395336, B', w679962 E w482921 _ sc.neg, w407195 ((w962158.int γ.1).v375454 w685942.1 (one_dvd _))
    (((w962158.int γ.1).mul w080424.v480196).v375454 w685942.1 ⟨2 * D₀ * D, by ring⟩) w685942.v480196,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨w881442, w799569 s1 up, w799569 s2 up, w799569 t.2.2.2 (by omega)⟩, ((w605206 g r _ n₂).2.1 _ _ _ w881442).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact w653472, ?_, ?_⟩⟩
  · rw [v2, w087246, ← Matrix.mul_add]
    exact w983115 (mulLeftLinearMap _ ℝ (toR (v886128 γ.1))) _ (fun a x => by
      have := w756336 (K := ℝ) (U := B') (A := v886128 γ.1 * a) x
      rwa [w642562.G.w838420] at this) _ w253539
  · have w747348 : w176804 ℝ (w292559 ℝ (pr (-p))) (w340883 T' + w292559 ℝ (-w)) ∈ w821985 ℝ L := w983115 (w176804 ℝ _) _
      (fun a x => w880168 (K := ℝ) _ a ▸ w756336 (bL _ a (r1 _) ((hB' a).1 x))) _ w253539
    have w583709 := add_mem (w414560 lL hss) (w642562.G.w085446.2 (add_mem (w756336 (K := ℝ) w382967) (Submodule.smul_mem _ (2 : ℝ)⁻¹ w747348)))
    have w462446 : w601501 (toR (v886128 γ.1) * w292559 ℝ (-w)) (toR (v886128 γ.1) * w340883 T') = w176804 ℝ (w292559 ℝ (-w)) (w340883 T') :=
      (w850252 (k := 1) (by
        have := congrArg (w292559 ℝ) w482001
        rw [w642562.G.w838420, w642562.G.w838420, w642562.G.w796599] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [w033705, w087246, w462446, w746773 w784294 w417174, ← add_assoc, ← w089991]
end w228282.w580425
