import P.M35156
import P.M69060
import P.M92900
import P.M95539
import P.M31695

set_option autoImplicit false
noncomputable section
namespace w175273.A
open Matrix Complex w581521 Filter Topology Metric MvPolynomial w892357
open w810138 (w300491 w613553)
open w810138.w468798 (w612121 sym w074208 w906474 w069117)
open w228282.w468798 (w679305)
open w581521.v783488 (w207321 w371974)

structure w961230 : Prop where
  (w630743 : w810138.w468798.w585370) (w345179 : w810138.w468798.w490032) (w030712 : w810138.w468798.w710860) (w573381 : w228282.w468798.w983438) (w537604 : w228282.w468798.w530718) (w135551 : w964983.w658972)

section
variable {a b : Type} [Fintype a] [Fintype b]
def w258383 (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem w128548 (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (w258383 φ).analyticAt v
theorem w160093 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (w128548 φ v)
theorem w188305 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem w441414 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (w258383 φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem w055157 (v w : E) : w069117 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (w069117 𝕜 A v w) 0 0 (w069117 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [w069117]
theorem w470354 {s : Set E} (h : w906474 𝕜 A s) (h' : w906474 𝕜 A' s) : w906474 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem v777765 {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem w687994 {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem w920520 {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [w687994, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem w304344 (a : w481439) (j : w961230) (g r L : ℕ) : ∃ π : w228282.w457624 g r L →* w810138.w467740 g, ∀ γ, (π γ).1 = w228282.w769232 γ.1.1 ∧ ∀ v ∈ w679305 g r,
    (w810138.den γ.1.1 (sym v)).det ≠ 0 ∧ w810138.w468798.w177209 γ.1 v ∈ w679305 g r ∧
      w228282.v918804 (sym (w810138.w468798.w177209 γ.1 v)) = w810138.v089970 (π γ).1 (w228282.v918804 (sym v)) := by
  have w066881 := a.l.w051665 g r
  have w894543 := a.l.w176739 g r
  have w079641 := a.G.f.w586532
  have ex : ∀ γ : w228282.w457624 g r L, ∃ (γ₀ : w810138.w467740 g) (b : w228282.w772616 g r ℚ) (c : w228282.w599178 r ℚ), γ₀.1 = w228282.w769232 γ.1.1 ∧ c.IsSymm ∧
      w810138.v886128 γ.1.1 = w228282.v453658 (w810138.v886128 γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := w066881.2.2.1 γ.1 (w228282.w822929 a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((w066881.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show w810138.v886128 (w228282.w769232 γ.1.1) = w228282.w769232 (w810138.v886128 γ.1.1) from rfl, h5, ((w066881.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 w694113 using ex
  have sp := fun γ : w810138.w467740 g => ((w079641 g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v w573381 => ?_⟩⟩
  · have := congrArg w228282.w769232 ((w694113 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (w694113 γ) (w694113 δ)).trans (((w066881.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((w066881.1 ℚ).2.2 _ (sp _) _ _).1, ((w066881.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (w810138.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [w894543.2.2.1 _ (w228282.w822929 a.l γ.2), ← e1]
      exact (((w079641 g).2.1 _).2 _ w573381.2).1
    obtain ⟨a0, a1, -⟩ := w894543.1 _ w573381
    have a2 := (w894543.2.1 (w228282.v918804 _) w573381.2 (w228282.w340883 (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← w694113] at a2
    obtain ⟨w747348, w583709, -⟩ := w894543.2.1 _ (((w079641 g).2.2.2 _ (sp (π γ))).2 (w228282.v918804 _) w573381.2).1
      (w810138.toR (w810138.v886128 (π γ).1) * w228282.w340883 (sym v) + w228282.w343542 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.w057649 g r).1 ℝ 0 0 0 0 0 (w228282.w343542 (b γ)) (w810138.toR (w810138.v886128 (π γ).1) * w228282.w340883 (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [w679305, Set.mem_setOf, ((j.w345179 _ _).2 _ d).2.1, (w079641 _).1, a2, (w079641 g).1]
    exact ⟨w747348, w583709⟩

open w581521.v783488.w851393 in
theorem w010760 {D : w063846} (c : v783488.w122178 D) (M : ℕ) : ∃ a ρ w418446 w193074, w371974 c M a ρ w418446 w193074 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ w193074 * w418446 = 1 ∧ D.v132842 D.y₀ * D.v132842 D.y₀ = D.v132842 D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : w295602 D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : w295602 D.n P → w427199 D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, w063846.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have w512847 : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (w512847 v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (w512847 v i))))
  refine ⟨fun γ v => c.cd (v089970 γ.1 (c.pt v)), (Units.coeHom _).comp (D.w499190 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, w078241 D.mem⟩
  · exact (congrArg c.cd (congrFun w174642.w213904.v834731 _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (w893910 (w206181 γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.w499379 _ (w206181 γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (w174642.w213904.w963817 _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact w116488 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact w736555 D.mem _)
    exact congrFun (congrFun this p) q

theorem w129632 (a : w481439) (x : w037870) (j : w961230) : w266326 := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.w589918 B.D
  obtain ⟨a₂, ρ₂, w418446, w193074, w583643, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := w304344 a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (w612121 (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (w810138.w468798.v498322 i k))
  have e : ∀ v (T : w427199 B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := w612121 (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have w459056 : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (w810138.w468798.w740389 (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (w810138.w468798.w177209 γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (w418446.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (w193074.map (rename .inr)),
    ((a.w382937 g r).1.preimage (w258383 Sum.inl).continuous).inter (c.op.1.preimage (w258383 Sum.inr).continuous), fun v w573381 => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(w583643.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ w573381.2).1]
    exact (congrArg (Sum.elim · _) (j.w345179 _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨w747348, w583709, -⟩ := (hπ γ.1).2 _ w573381.1
    obtain ⟨w462446, -, -, w810668⟩ := (j.w345179 _ _).2 _ w747348
    obtain ⟨w623347, w355749, w331617⟩ := (h₁ _ w573381.2).2 γ.2
    exact ⟨⟨w583709, w623347⟩, w188305 (w160093 _ w462446) (w160093 _ w355749), fun δ => congrArg₂ Sum.elim (w810668 _).2 (w331617 _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → w612121 (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (w583643.2 _).1, (w583643.2 _).2, Matrix.map_neg _ (map_neg (eval v)), w459056,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : w892357 g} (G : w551701 B r L M)
theorem w411693 (γ : v783488.w467740 G.w281695) {v : v783488.w541248 G.w281695} (h : v ∈ G.w281695.X) :
    v783488.w177209 γ v = Sum.elim (w810138.w468798.w177209 γ.1.1 (v ∘ .inl)) (G.c.cd (v089970 γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (v783488.w300216 γ h).trans (G.ha γ v).1
theorem w717387 (R : Type) [CommRing R] (γ : v783488.w467740 G.w281695) :
    v783488.w154094 R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • w810138.w468798.w154094 R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [v783488.w154094, show G.w281695.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [w810138.w468798.w154094, -zsmul_eq_mul]
end w175273.A
