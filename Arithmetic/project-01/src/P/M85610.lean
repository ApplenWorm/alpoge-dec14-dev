import P.M90680
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w413276
variable {n r : ℕ}

theorem v460242 {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (v804236 z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => w656176 θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (v804236 z i) (Pi.single k a) else 0 := by
  have e : (fun z => w656176 θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ w066048 ℝ i :=
    funext fun z => congrFun (w002699 (fun i => θ i (v804236 z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (w066048 ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (w066048 ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (v804236 z i) (v804236 (Pi.single _ a) i) = _
  rw [w665959]
  by_cases t : i = i' <;> simp [t]

@[reducible] def v015092 (r : ℕ) (X : w990568 n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (w976568 _ _).v509008.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem w250974 (X : w990568 n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (w528749 : ∀ y, w516496 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, w660551 c ∧ y ∈ c.source ∧ w693941 (w646849 (fun y => w236842 fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.w250974 (π y i)
  have h := w976568 π c
  refine ⟨mk π c, w656176 θ, w499379 w528749 h hc, h.v509008.2 hm, (h.ev (h.v509008.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : w646849 (fun y => w236842 fun i => X.g (π y i)) (mk π c) (mk π c x) = w236842 fun i => w646849 X.g (c i) (c i (π x i)) := by
    unfold w646849
    rw [(w742965 w528749 h hc hx).1, (mk π c).left_inv hx, w029749]
    exact congrArg w236842 (funext fun i => by rw [(c i).left_inv (h.v509008.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨w471955 fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [v024928, w044465, v460242 fun i => (q i).1, w863049]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem w528749 (r : ℕ) (X : w990568 n) (y : Fin r → X.M) :
    w516496 (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (v015092 r X) y) :=
  w976568 (.refl _) fun i => chartAt (E n) (y i)

def w857491 (r : ℕ) (X : w990568 n) : w990568 (r * n) :=
  letI := v015092 r X
  { M := Fin r → X.M
    ch := v015092 r X
    w499379 := fun y => w499379 (π := .refl _) (w528749 r X) (w528749 r X y) fun i => X.w499379 (y i)
    g := fun y => w236842 fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => w944955 fun _ => X.pos _
    w250974 := w250974 X (π := .refl _) (w528749 r X) }
end w675311.w776185.w413276

namespace w675311.w776185
theorem w295035 : v285448 → w095059 := fun _ _ r X =>
  ⟨w413276.w857491 r X, .refl (Fin r → X.M), fun y => ⟨(w413276.w528749 r X y).1, (w413276.w528749 r X y).2⟩, fun y w => w413276.w726607 (fun i => X.g (y i)) w⟩
end w675311.w776185
