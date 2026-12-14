import P.M44636
import P.M70280
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w507480 {R R' : Type} [Field R] [Field R'] (f : R →+* R') (a : v460876 g R) (v : w772616 g r R)
    (v' : Matrix (Fin r) (w613553 g) R) (S c d : w599178 r R) :
    (w683382 a v v' S c d).map f = w683382 (a.map f) (v.map f) (v'.map f) (S.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  simp only [w683382, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp
theorem w220188 : w228282.toC (1 : v460876 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w746070 (v : w772616 g r ℚ) (s : w599178 r ℚ) : w228282.toC (v453658 1 v s) = v453658 1 (v.map Rat.cast) (s.map Rat.cast) := by
  have h : (vᵀ * J (Fin g) ℚ).map (Rat.cast : ℚ → ℂ) = (v.map (Rat.cast : ℚ → ℂ))ᵀ * J (Fin g) ℂ :=
    w766806 (Rat.castHom ℂ).toAddMonoidHom vᵀ
  have o : (1 : w599178 r ℚ).map (Rat.castHom ℂ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine (w507480 (Rat.castHom ℂ) _ _ _ _ _ _).trans ?_
  rw [v453658, o, ← h, ← v146168, Matrix.mul_one, Matrix.mul_one]
  congr 1
  · exact w220188
  · ext i j; simp
  · ext i j; simp
theorem w526850 {G : ℕ} (γ : w467740 G) : w228282.toC (v886128 γ.1) = w154094 ℂ γ := by ext i j; simp [w228282.toC, v886128, w154094]

structure w196953 (α α' : v460876 (g + r) ℚ) : Prop where
  w837989 : v879467 α
  mul : α * α' = 1
  conj : ∀ t a x (S : w599178 r ℂ), w238469 a → S.IsSymm → ∃ x' S', S'.IsSymm ∧
    w228282.toC α * v602622 t a x S * w228282.toC α' = v602622 t a x' S'
theorem v099498 (m1 : w819929) (w066881 : w867821) (v : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm) : w196953 (v453658 1 v s) (v453658 1 (-v) (-s)) := by
  obtain ⟨w456038, w475049, w303567⟩ := (w066881 g r).1 ℚ
  have h : v453658 1 v s * v453658 1 (-v) (-s) = 1 := by
    rw [(w303567 1 (one_mem _) v s).2.1, ← w853254, Matrix.one_mul, Matrix.one_mul, map_neg, w853254, w419177,
      add_neg_cancel, add_neg_cancel, neg_zero, smul_zero, add_zero, w475049]
  refine ⟨(w456038 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩, h, fun t a x S ha hS => ⟨_, _, ?_, by
    rw [w746070 v s, ((((w066881 g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 t a x S ha), ← w746070, Matrix.mul_assoc, ← w128584,
      h, w220188, Matrix.mul_one, inv_one, Matrix.mul_one, Matrix.one_mul a]⟩⟩
  exact ((hS.add (w573579 m1 _ _)).sub ((w573579 m1 _ _).smul _)).add ((hs.map _).smul _)
theorem w674483 (m1 : w819929) (w066881 : w867821) (v : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm) :
    ∃ α', w196953 (v453658 1 v s) α' ∧ w196953 α' (v453658 1 v s) :=
  ⟨_, v099498 m1 w066881 v hs, by simpa only [neg_neg] using v099498 m1 w066881 (-v) hs.neg⟩
theorem w196953.v500393 {α α' : v460876 (g + r) ℚ} (h : w196953 α α') : w228282.toC α * w228282.toC α' = 1 := by rw [← w128584, h.mul, w220188]
def w391106 {K : Type} [Field K] (a a' : v460876 g K) : v460876 g K →ₗ[K] v460876 g K :=
  LinearMap.mulRight K a' ∘ₗ LinearMap.mulLeft K a
theorem w170962 {K : Type} [Field K] (a a' y : v460876 g K) : w391106 a a' y = a * y * a' := rfl
theorem w283938 {K : Type} [Field K] {a a' : v460876 g K} (h : a' * a = 1) (y z : v460876 g K) :
    w391106 a a' (y * z) = w391106 a a' y * w391106 a a' z := by
  simp only [w170962, Matrix.mul_assoc, ← Matrix.mul_assoc a' a, h, Matrix.one_mul]
theorem w554814 {K : Type} [Field K] {a a' : v460876 g K} (h : a * a' = 1) (y : v460876 g K) : w391106 a a' (w391106 a' a y) = y := by
  simp only [w170962, Matrix.mul_assoc, ← Matrix.mul_assoc a a', h, Matrix.one_mul, Matrix.mul_one]
theorem w663098 (a a' y : v460876 g ℚ) : w228282.toC (w391106 a a' y) = w391106 (w228282.toC a) (w228282.toC a') (w228282.toC y) := by
  rw [w170962, w170962, w128584, w128584]

theorem w074169 (m1 : w819929) {Γ : Subgroup (w467740 (g + r))} {A : v460876 (g + r) ℚ} (h : w153331 Γ A) (V : Submodule ℂ (v460876 (g + r) ℂ))
    {t : ℂ} {a : v460876 g ℂ} {v : w772616 g r ℂ} {S : w599178 r ℂ} (ha : w238469 a) (hS : S.IsSymm)
    (hV : ∀ γ ∈ Γ, w919917 ℂ γ (v602622 t a v S) - v602622 t a v S ∈ V) : w228282.toC A * v602622 t a v S - v602622 t a v S * w228282.toC A ∈ V := by
  obtain ⟨n, c, γ, hγ, h⟩ := h
  have h1 := w699484 (LinearMap.eqLocus (LinearMap.mulLeft ℂ (w228282.toC A) - LinearMap.mulRight ℂ (w228282.toC A))
    (∑ i, (c i : ℂ) • (w391106 (w154094 ℂ (γ i)) (w154094 ℂ (γ i)⁻¹) - LinearMap.id))) (v602622 t a v S) fun l => by
      have h2 := ((m1 g r).2.1 ℚ _ (l t)).2 ⟨_, _, _, w666946 l.toAddMonoidHom ha, hS.map _,
        w728194 l.toAddMonoidHom t a v S⟩
      have h3 := congrArg (Algebra.linearMap ℚ ℂ).mapMatrix (h _ ⟨h2.1, _, h2.2⟩)
      have e : ∀ x : v460876 (g + r) ℚ, (Algebra.linearMap ℚ ℂ).mapMatrix x = w228282.toC x := fun _ => rfl
      rw [map_sum] at h3
      simp only [map_smul] at h3
      simp only [e, w945738, w128584, w526850, ← Rat.cast_smul_eq_qsmul ℂ] at h3
      rw [LinearMap.mem_eqLocus, LinearMap.sum_apply]
      exact h3
  rw [LinearMap.mem_eqLocus, LinearMap.sum_apply] at h1
  exact (congrArg (· ∈ V) h1).mpr (V.sum_mem fun i _ => V.smul_mem _ (hV _ (hγ i)))

theorem w887455 : w238603 := by
  intro m1 w066881 w258653 w399601 w595057 g r B Γ 𝔩 𝔫 H M hH w696303 hUp T hT A hA
  obtain ⟨v₀, s₀, B₁, L, hs, w881442, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := w674483 m1 w066881 v₀ hs
  generalize v453658 1 v₀ s₀ = α at *
  have w821773 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ w391106 α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have w221389 : w773707 α' 𝔩 (mk false 𝔫 B₁ L) := fun X => by
    rw [w821773, Matrix.inv_eq_right_inv F'.mul, ← w170962, w554814 F.mul]
  have hm : T ∈ w982834 g r := (M.w831843 T hT).1.1
  obtain ⟨d1, -, -, k⟩ := w258653 g r T hm
  obtain ⟨w456038, w475049, -⟩ := k α' F'.w837989
  obtain ⟨x, hx, e⟩ := w595057 g r 𝔫 B₁ L (w913766 α' T) (H.comap (w391106 (w228282.toC α) (w228282.toC α'))) w881442
    ((((w399601 g r α' F'.w837989).2.2.2 _ _ w221389).2.2 T hm).1 (M.w831843 T hT).1) M.w323419
    (fun a ha b hb => by
      rw [Submodule.mem_comap, map_sub, w283938 F'.v500393, w283938 F'.v500393]
      exact hH _ ha _ hb)
    (fun y hy => by
      obtain ⟨a, v, S, h1, h2, h3, h4⟩ := hUp _ hy
      obtain ⟨v', S', h5, w911673⟩ := F'.conj 0 a v S h1 h2
      exact ⟨a, v', S', h1, h5, by rw [← w911673, ← h3, ← w170962, w554814 F'.v500393], h4⟩)
    (fun X hX V t a v S ha hS h1 h2 => by
      obtain ⟨v', S', h5, w911673⟩ := F.conj t a v S ha hS
      have h7 : ∀ x ∈ H, w391106 (w228282.toC α') (w228282.toC α) x ∈ H.comap (w391106 (w228282.toC α) (w228282.toC α')) := fun x hx => by
        rwa [Submodule.mem_comap, w554814 F.v500393]
      have w376869 := w074169 m1 (M.span _ ((w821773 X).1 hX)) (V.comap (w391106 (w228282.toC α') (w228282.toC α))) (t := t) (v := v') ha h5
        fun γ hγ => w696303 γ hγ _ _ (fun x hx z hz => by
          rw [Submodule.mem_comap, map_sub, w283938 F.v500393, w283938 F.v500393]
          exact h1 _ (h7 x hx) _ hz) fun x hx => by
          rw [Submodule.mem_comap, map_sub, w283938 F.v500393, w283938 F.v500393, ← w911673, ← w170962, w554814 F'.v500393]
          exact h2 _ (h7 x hx)
      rwa [Submodule.mem_comap, map_sub, w283938 F.v500393, w283938 F.v500393, ← w911673, ← w170962, w663098, w554814 F'.v500393,
        w554814 F'.v500393] at w376869)
    (w391106 α' α A) ((w821773 _).2 (by rwa [w554814 F.mul]))
  refine ⟨_, hx, ?_⟩
  rw [← sub_eq_zero, ← w606434, w889202 (w258653 g r _ w456038).1, w475049, Matrix.inv_eq_right_inv F'.v500393, ← w170962 (w228282.toC α'),
    w663098] at e
  have h1 := congrArg (w391106 (w228282.toC α) (w228282.toC α')) e
  have o : w391106 (w228282.toC α) (w228282.toC α') 1 = 1 := by rw [w170962, Matrix.mul_one, F.v500393]
  rw [w283938 F'.v500393, w283938 F'.v500393, map_sub, map_sub, map_add, map_smul, o, w554814 F.v500393, w554814 F.v500393,
    map_zero] at h1
  rwa [← sub_eq_zero, ← w606434, w889202 d1]

theorem w651467 (m1 : w819929) (w258653 : w781981) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    ∃ v S, S.IsSymm ∧ w779923 T = v602622 I (v708981 (w040329 (v918804 T))) v S := by
  refine ⟨_, _, IsSymm.sub (IsSymm.smul ?_ _) (((w573579 m1 _ _).map _).smul _), (w258653 g r T hT).2.2.1⟩
  refine (hT.1.submatrix _).add (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]

theorem w343301 : w408971 := by
  intro w079641 _ _ m1 w066881 w258653 _ _ g r B Γ 𝔩 𝔫 M T hT w431854 hB
  obtain ⟨v₀, s₀, B₁, L, hs, w881442, hC⟩ := M.shape
  obtain ⟨α', F, F'⟩ := w674483 m1 w066881 v₀ hs
  generalize v453658 1 v₀ s₀ = α at *
  have w821773 : ∀ X, X ∈ mk false 𝔫 B₁ L ↔ w391106 α α' X ∈ 𝔩 := fun X => by
    rw [hC X, Matrix.inv_eq_right_inv F.mul]; rfl
  have hm : ∀ T ∈ B, T ∈ w982834 g r := fun T hT => (M.w831843 T hT).1.1
  have hG : ∀ T ∈ B, ∃ v S, w391106 (w228282.toC α) (w228282.toC α') (v602622 I (v708981 (w040329 (v918804 T))) v S) = w779923 T := fun T hT => by
    obtain ⟨v, S, h1, h2⟩ := w651467 m1 w258653 (hm T hT)
    obtain ⟨v', S', -, h3⟩ := F'.conj I _ v S (w779766 (τ := v918804 T) (hm T hT).2.1) h1
    exact ⟨v', S', by rw [← h3, ← w170962, w554814 F.v500393, h2]⟩
  have down : ∀ (𝔨 : Lie (g + r)) a v S, w391106 (w228282.toC α) (w228282.toC α') (v602622 0 a v S) ∈ w228282.v015092 𝔨 → ∀ l : ℂ →ₗ[ℚ] ℚ,
      w391106 α α' (v602622 0 (a.map l) (v.map l) (S.map l)) ∈ 𝔨 := fun 𝔨 a v S h l => by
    have h1 := w210872 h l
    have h2 : (v602622 0 a v S).map l = v602622 (l 0) (a.map l) (v.map l) (S.map l) := w728194 l.toAddMonoidHom 0 a v S
    rwa [w170962, w228282.toC, w228282.toC, w973129, w869529, h2, map_zero] at h1
  have w751357 : ∀ A ∈ 𝔩, w228282.toC A * w779923 T - w779923 T * w228282.toC A ∈ w228282.v015092 w431854 := fun A hA => by
    obtain ⟨v, S, h1, h2⟩ := w651467 m1 w258653 (hm T hT)
    rw [h2]
    refine w074169 m1 (M.span A hA) _ (w779766 (τ := v918804 T) (hm T hT).2.1) h1 fun γ hγ => ?_
    have h3 := (hB ((M.w050415 γ hγ).2.1 T hT)).2
    rwa [(w079641 _).1, ((w258653 g r T (hm T hT)).2.2.2 _ ((w066881 g r).2.2.1 γ (M.w050415 γ hγ).1).1).2.1, w526850, w155566,
      h2] at h3
  obtain ⟨l, hl⟩ := w005627
  obtain ⟨v₁, S₁, w417284⟩ := hG T hT
  have w513829 : w238469 (v708981 (w040329 (v918804 T))) := w779766 (τ := v918804 T) (hm T hT).2.1
  have key : ∀ v ∈ B₁, ∀ S ∈ L, ∃ S', (v = 0 → S' = (2 : ℚ) • S) ∧ S' ∈ L ∧ w391106 α α' (v602622 0 0 v S') ∈ w431854 := by
    intro v w573381 S hS
    have hA := (w821773 _).1 ((v532134 m1 w881442 _).2 ⟨0, 𝔫.zero_mem, v, w573381, S, hS, rfl⟩)
    have h1 := w751357 _ hA
    have h2 := (w228282.v015092 𝔩).neg_mem ((M.w831843 T hT).1.2.2 _ hA)
    rw [neg_sub] at h2
    rw [← w417284, w663098, ← w283938 F'.v500393, ← w283938 F'.v500393, ← map_sub, w241209, w075141, w474558 m1 w770359 w513829,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, sub_self] at h1 h2
    have h3 := down _ _ _ _ h1 (l ∘ₗ imLm.restrictScalars ℚ)
    have h4 := down _ _ _ _ h2 (l ∘ₗ imLm.restrictScalars ℚ)
    have e : (0 - v708981 (w040329 (v918804 T)) * v.map (Rat.cast : ℚ → ℂ) + I • v.map (Rat.cast : ℚ → ℂ) - (0 : ℂ) • v₁).map
        (l ∘ₗ imLm.restrictScalars ℚ) = v := by
      rw [← w276835, ← w203413]
      ext i j
      simp [v708981, hl]
    rw [e, Matrix.map_zero _ (map_zero _)] at h3 h4
    obtain ⟨_, -, _, -, S', hS', h5⟩ := (v532134 m1 w881442 _).1 ((w821773 _).2 h4)
    refine ⟨_, fun h0 => ?_, (w108492 m1 h5).2.2 ▸ hS', h3⟩
    rw [h0, w768591, w932000]
    ext i j
    simpa using hl (2 * S i j)
  have hL : ∀ S ∈ L, w391106 α α' (v602622 0 0 0 S) ∈ w431854 := fun S hS => by
    obtain ⟨S', h1, -, h2⟩ := key 0 B₁.zero_mem _ (L.smul_mem (2 : ℚ)⁻¹ hS)
    rwa [h1 rfl, smul_inv_smul₀ two_ne_zero] at h2
  have hV : ∀ v ∈ B₁, ∀ S ∈ L, w391106 α α' (v602622 0 0 v S) ∈ w431854 := fun v w573381 S hS => by
    obtain ⟨S', -, h1, h2⟩ := key v w573381 S hS
    have h3 := w431854.add_mem h2 (hL _ (L.sub_mem hS h1))
    rwa [← map_add, w659188 m1, add_zero, add_zero, add_zero, add_sub_cancel] at h3
  let 𝔪 : Lie g :=
    { w660852 g ℚ ⊓ w431854.toSubmodule.comap (w391106 α α' ∘ₗ w906864 m1 ℚ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) with
      lie_mem' := fun {x y} hx hy => by
        have h1 : w391106 α α' (v602622 0 x 0 0) * w391106 α α' (v602622 0 y 0 0) - w391106 α α' (v602622 0 y 0 0) * w391106 α α' (v602622 0 x 0 0) ∈ w431854 :=
          w431854.lie_mem hx.2 hy.2
        have h2 : xᵀ * J (Fin g) ℚ + J (Fin g) ℚ * x = 0 := hx.1
        have h3 : yᵀ * J (Fin g) ℚ + J (Fin g) ℚ * y = 0 := hy.1
        rw [← w283938 F'.mul, ← w283938 F'.mul, ← map_sub, w450718 m1 hx.1 hy.1, Matrix.mul_zero, Matrix.mul_zero,
          sub_self, w580215] at h1
        refine ⟨?_, h1⟩
        change (x * y - y * x)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (x * y - y * x) = 0
        rw [transpose_sub, transpose_mul, transpose_mul]
        linear_combination (norm := noncomm_ring) yᵀ * h2 - xᵀ * h3 + h2 * y - h3 * x }
  have hn : 𝔫 ≤ 𝔪 := M.least 𝔪 fun T₁ h₁ T₂ h₂ => w699484 _ _ fun l' => by
    refine w884038 (U := 𝔪.toSubmodule) ?_
    obtain ⟨w₁, R₁, e₁⟩ := hG T₁ h₁
    obtain ⟨w₂, R₂, e₂⟩ := hG T₂ h₂
    have h1 := (w228282.v015092 w431854).sub_mem (hB h₂).2 (hB h₁).2
    have h2 := ((M.w831843 T₁ h₁).2.1 h₂).2
    rw [sub_sub_sub_cancel_right] at h1
    rw [← e₁, ← e₂, ← map_sub, w979114 m1, sub_self, ← w199307] at h1 h2
    have h3 := down _ _ _ _ h1 (l' ∘ₗ reLm.restrictScalars ℚ)
    obtain ⟨a, ha, v, w573381, S, hS, h5⟩ := (v532134 m1 w881442 _).1 ((w821773 _).2 (down _ _ _ _ h2 (l' ∘ₗ reLm.restrictScalars ℚ)))
    have w911673 : (w040329 (v918804 T₂) - w040329 (v918804 T₁)).map l' = a := (w108492 m1 h5).1
    rw [h5] at h3
    have h7 := w431854.sub_mem h3 (hV v w573381 S hS)
    rw [← map_sub, w979114 m1, sub_self, sub_self, sub_self, sub_zero] at h7
    rw [w911673]
    exact ⟨w881442.1 a ha, h7⟩
  intro A hA
  obtain ⟨a, ha, v, w573381, S, hS, e⟩ := (v532134 m1 w881442 _).1 ((w821773 (w391106 α' α A)).2 (by rwa [w554814 F.mul]))
  have h1 : w391106 α α' (v602622 0 a 0 0) ∈ w431854 := (hn ha).2
  have h2 := w431854.add_mem h1 (hV v w573381 S hS)
  rwa [← map_add, w659188 m1, add_zero, add_zero, zero_add, zero_add, ← e, w554814 F.mul] at h2

theorem w338237 : w575650 := by
  intro w079641 w497427 w599009 c2 w066881 w894543 g r B Γ 𝔩 𝔫 M ⟨T, hT⟩ γ hγ h4
  obtain ⟨p1, p2, w042049⟩ := M.w050415 γ hγ
  obtain ⟨w087246, γ₀, -, -, w105579, -⟩ := (w066881 g r).2.2.1 γ p1
  obtain ⟨⟨hm, -⟩, -, ht, hw⟩ := M.w831843 T hT
  obtain ⟨w456038, -, w475049⟩ := (w066881 g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (w456038 _).1 w087246
  have h5 : γ' = v886128 γ₀.1 := by rw [← (w475049 γ' h1 b c).1, ← h3, w105579]; rfl
  subst h5
  have w911673 : v918804 (v089970 γ.1 T) = w913766 (v886128 γ₀.1) (v918804 T) := by
    obtain ⟨a1, a2, -⟩ := (w894543 g r).1 T hm
    conv_lhs => rw [(w079641 _).1, h3, ← a1, ((w894543 g r).2.1 _ ht.1.1 _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [v918804, v749107]
  rw [← w105579] at w042049 h4
  have h7 : v089970 γ₀.1 '' w810138.v460018 𝔫 (v918804 T) = w810138.v460018 𝔫 (v918804 T) := by
    rw [funext ((w079641 g).1 γ₀.1), (((w599009 g _ h1).2.2 _ _ w042049).2.2 _ ht.1.1).2.2.2.1, ← w911673]
    exact ((w497427 g 𝔫 _ ht.1).2.1 _ (hw _ (p2 T hT))).2.1
  have w376869 : w769232 (w154094 ℂ γ) = w154094 ℂ γ₀ := by rw [w154094, w154094, w105579]; rfl
  rw [w376869]
  refine ⟨fun z hz => by rw [← w526850, ← w128584, ← w128584, (c2 g 𝔫 _ γ₀ ht h7).2 h4 z hz], fun a ha => ?_⟩
  rw [w155566]
  refine w121806 ((w228282.v015092 𝔫).comap (w391106 (w154094 ℂ γ₀) (w154094 ℂ γ₀⁻¹))) (fun A hA => ?_) ha
  have w004267 := (w042049 A).1 hA
  rw [show (v886128 γ₀.1)⁻¹ = v886128 γ₀⁻¹.1 from w155566 ℚ γ₀] at w004267
  rw [Submodule.mem_comap, ← w526850, ← w526850, ← w663098]
  exact w338315 w004267

end w228282.w468798.w799655
