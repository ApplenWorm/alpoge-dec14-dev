import P.M75429

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex Filter Topology
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g M : ℕ}

abbrev w732858 (p : w612121 g) : w300491 g := sym (Pi.single p 1)
def w879939 (p : w612121 g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * w732858 p q.1 q.2 * f q.1 q.2
theorem w322132 {ν : Type} {φ : ν → w541248 g → ℂ} {b : ℕ} (p : w612121 g) {f : Fin g → Fin g → w541248 g → ℂ} (h : ∀ i j, v921748 φ b (f i j)) :
    v921748 φ b fun v => w879939 p fun i j => f i j v := v921748.v078602 _ fun q => (h q.1 q.2).w040872 _
theorem w225178 (p : w612121 g) (f f' : Fin g → Fin g → ℂ) : w879939 p (fun i j => f i j + f' i j) = w879939 p f + w879939 p f' := by
  simp only [w879939, mul_add, Finset.sum_add_distrib]
theorem w187370 (p : w612121 g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, w879939 p (f k) * a k = w879939 p fun i j => ∑ k, f k i j * a k := by
  simp only [w879939, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem w839791 (p : w612121 g) (x y : Fin g → ℂ) :
    w879939 p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ w732858 p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, w879939 p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ w732858 p *ᵥ y) := fun x y => by
    simp only [w879939, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [w225178, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, w625279, dotProduct_comm]; ring

section
variable (w664351 : w878967) (w410163 : w914625) (hM : w435135 g M) (p : w612121 g) {μ : (w217210 g → ℂ) → w541248 g → ℂ} (f : w075604 μ) {v : w541248 g} (w573381 : v ∈ w583508 g)
include w664351 w410163 hM f w573381
theorem w579870 : v541060 v (w689064 M p v) (fun u => μ 1 u / w744651 M u) (w879939 p fun i j => μ (w187560 M v i j) v / w744651 M v) := by
  simpa only [Pi.one_apply, mul_one, w879939] using w747129 w664351 f w573381 w410163 hM p (w660314 w664351)
theorem w110546 : ∃ d : Fin g → ℂ, (∀ j, v541060 v (w689064 M p v) (fun u => μ (fun x => x j) u / w744651 M u) (d j)) ∧
    ∀ k, (d ᵥ* (w469781 M v)⁻¹) k = w879939 p (fun i j => μ (w850106 M v i j k) v / w744651 M v) +
      ((fun l => μ (w951289 M v l) v / w744651 M v) ᵥ* (w732858 p * (2 * Real.pi * I : ℂ) • v674267 M v)) k := by
  refine ⟨fun l => w879939 p fun i j => μ (fun u => w187560 M v i j u * u l) v / w744651 M v,
    fun j => w747129 w664351 f w573381 w410163 hM p (w057905 w664351 j), fun k => ?_⟩
  have c := fun z i => w689460 w664351 (w777558 w664351 z) (w067082 w664351 M v i)
  have e : ∀ i j, ∑ l, μ (fun u => w187560 M v i j u * u l) v / w744651 M v * (w469781 M v)⁻¹ l k = μ (w850106 M v i j k) v / w744651 M v +
      (v674267 M v i k * (μ (w951289 M v j) v / w744651 M v) + v674267 M v j k * (μ (w951289 M v i) v / w744651 M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← w030235 w664351 f w573381 (w288832 w664351 v i j), ← f.w040872, ← f.w040872, ← f.add' (w555021 w664351 w573381) (c _ _) (c _ _),
      ← f.add' (w555021 w664351 w573381) (w581177 w664351 v i j k) (w476676 w664351 (c _ _) (c _ _))]
    congr 2; funext u; simp only [w187560, w850106]; ring
  refine (w187370 p (fun l i j => μ (fun u => w187560 M v i j u * u l) v / w744651 M v) _).trans ?_
  simp only [e]
  rw [w225178, w839791 p _ fun i => v674267 M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem w403617 : w667099 := by
  intro w664351 w075181 w410163 w636601 g M hM
  have w718683 := w090624 w664351 w075181 w636601 hM
  have w261701 := w580064 w664351 w636601 hM
  have nb : ∀ v ∈ w583508 g, ∀ᶠ u in 𝓝 v, u ∈ w583508 g := fun v w573381 => (w664351 g).2.2.2.2.1.mem_nhds w573381
  have ne : ∀ v ∈ w583508 g, ∀ i j c, w385834 M (w221971 i + w221971 j) c 1 v ≠ 0 := fun v w573381 => ((w410163 g M hM).2.2 v w573381).1
  have n1 : ∀ v ∈ w583508 g, ∀ i, w385834 M (w221971 (some i)) 0 1 v ≠ 0 := fun v w573381 i => by simpa [w221971] using ne v w573381 (some i) none 0
  have n0 : ∀ v ∈ w583508 g, w744651 M v ≠ 0 := fun v w573381 => w273378 w410163 hM w573381 0
  have w523663 : ∀ v ∈ w583508 g, (w469781 M v).det ≠ 0 := fun v w573381 => ((w410163 g M hM).2.2 v w573381).2.1
  let o : w529675 g M := fun _ => ⟨0, hM.v585129⟩
  have w136914 : ∀ i j, v921748 (w353116 M) 1 fun v => w744651 M v / w385834 M (w221971 i + w221971 j) 0 1 v := fun i j =>
    v921748.v910903 (φ := w353116 M) (.inr (.inr ((i, j), o)))
  have w674330 : ∀ i, v921748 (w353116 M) 1 fun v => w744651 M v / w385834 M (w221971 (some i)) 0 1 v := fun i => by simpa [w221971] using w136914 (some i) none
  have w822176 : ∀ {μ}, w075604 μ → ∀ v ∈ w583508 g, ∀ k, μ (w951289 M v k) v / w744651 M v =
      ∑ j, μ (fun x => x j) v / w744651 M v * (w469781 M v)⁻¹ j k := fun f v w573381 k => by
    have := w030235 (M := M) w664351 f w573381 (w660314 w664351) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : w612121 g) (μ : (w217210 g → ℂ) → w541248 g → ℂ) v => w879939 p fun i j => μ (w187560 M v i j) v / w744651 M v
  let d3 := fun (p : w612121 g) (μ : (w217210 g → ℂ) → w541248 g → ℂ) k v => w879939 p fun i j => μ (w850106 M v i j k) v / w744651 M v
  let ρ : w612121 g → w541248 g → w300491 g := fun p v => of fun l k => (d3 p (w385834 M (w221971 (some l)) 0) k v -
    (1 : w300491 g) l k * d2 p (w385834 M (w221971 (some l)) 0) v) * (w744651 M v / w385834 M (w221971 (some l)) 0 1 v)
  have w773124 : ∀ p l k, v921748 (w353116 M) 91 fun v => ρ p v l k := fun p l k =>
    ((w322132 p fun i j => (w718683 _ _).w030712 i j k).v121055 ((w322132 p (w718683 _ _).w367541).w040872 _)).mul (w674330 l)
  let h : w541248 g → w300491 g := fun v => (2 * Real.pi * I : ℂ) • v674267 M v
  have w187344 : ∀ p, ∀ v ∈ w583508 g, w933418 v (w689064 M p v) (w469781 M) ((ρ p v + w732858 p * h v) * w469781 M v) := fun p v w573381 => by
    have hB := mul_nonsing_inv _ (w523663 v w573381).isUnit
    choose d hd e using fun l => w110546 w664351 w410163 hM p (w718683 (w221971 (some l)) 0).f w573381
    have k : w933418 v (w689064 M p v) (w469781 M) (of fun l j => (d l j - w469781 M v l j * d2 p (w385834 M (w221971 (some l)) 0) v) *
        (w744651 M v / w385834 M (w221971 (some l)) 0 1 v)) := fun l j => by
      have a := n1 v w573381 l
      have b := n0 v w573381
      refine (((hd l j).v964276 (w579870 w664351 w410163 hM p (w718683 _ _).f w573381) (div_ne_zero a b)).congr
        ((nb v w573381).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [w469781, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * w469781 M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (w523663 v w573381).isUnit)
    ext l k
    have a := n1 v w573381 l
    have b := n0 v w573381
    have q : (fun i => w385834 M (w221971 (some l)) 0 (w951289 M v i) v / w744651 M v) =
        (w385834 M (w221971 (some l)) 0 1 v / w744651 M v) • Pi.single l 1 := by
      funext i
      rw [w822176 (w718683 _ _).f v w573381, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [w469781, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - w469781 M v l j * d2 p (w385834 M (w221971 (some l)) 0) v) * (w744651 M v / w385834 M (w221971 (some l)) 0 1 v)) *
        (w469781 M v)⁻¹) l k = ((d l ᵥ* (w469781 M v)⁻¹) k - (w469781 M v * (w469781 M v)⁻¹) l k * d2 p (w385834 M (w221971 (some l)) 0) v) *
          (w744651 M v / w385834 M (w221971 (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ w583508 g, w933418 v (w689064 M p v) (fun u => (w469781 M u)⁻¹) (-((w469781 M v)⁻¹ * (ρ p v + w732858 p * h v))) := fun p v w573381 => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (w523663 v w573381).isUnit, Matrix.mul_one] using (w187344 p v w573381).v308409 (w523663 v w573381)
  have w128438 : ∀ p a, ∃ D, v921748 (w353116 M) 200 D ∧ ∀ v ∈ w583508 g, v541060 v (w689064 M p v) (w353116 M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (w322132 p (w261701 c).w367541).mono, fun v w573381 => w579870 w664351 w410163 hM p (w261701 c).f w573381⟩
    · refine ⟨_, ((w322132 p fun i j => (w261701 c).w030712 i j k).mono.v121055 (v921748.v078602 Finset.univ fun l => ((w261701 c).w630743 l).mul (w773124 p l k))).mono,
        fun v w573381 => ?_⟩
      obtain ⟨d, hd, e⟩ := w110546 w664351 w410163 hM p (w261701 c).f w573381
      refine ((v541060.v078602 Finset.univ fun j => (hd j).mul (dA p v w573381 j k)).congr
        ((nb v w573381).mono fun u hu => (w822176 (w261701 c).f u hu k).symm)).eq ?_
      have q : (fun l => w268332 M c (w951289 M v l) v / w744651 M v) = (fun j => w268332 M c (fun x => x j) v / w744651 M v) ᵥ* (w469781 M v)⁻¹ :=
        funext (w822176 (w261701 c).f v w573381)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => w268332 M c (fun x => x j) v / w744651 M v) ᵥ* _) k =
        _ - ((fun l => w268332 M c (w951289 M v l) v / w744651 M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : w314287 g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((w322132 p (w718683 (w221971 i + w221971 j) fun i => c i).w367541).mul ((v921748.v910903 a).mul (v921748.v910903 a))).v480196).mono, fun v w573381 => ?_⟩
      have a1 := ne v w573381 i j fun i => c i
      have b := n0 v w573381
      refine (((v541060.const 1).v964276 (w579870 w664351 w410163 hM p (w718683 _ _).f w573381) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, w353116]; field_simp; ring
  refine ⟨fun a v w573381 => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((w261701 c).f.w464246 _ (w660314 w664351) v (w555021 w664351 w573381)).fun_div ((w718683 0 0).f.w464246 _ (w660314 w664351) v (w555021 w664351 w573381)) (n0 v w573381)
    · obtain ⟨D, -, hD⟩ := w128438 ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v w573381).1
    · exact ((w718683 0 0).f.w464246 _ (w660314 w664351) v (w555021 w664351 w573381)).fun_div ((w718683 _ _).f.w464246 _ (w660314 w664351) v (w555021 w664351 w573381))
        (ne v w573381 i j _)
  · obtain ⟨D, h1, h2⟩ := w128438 p a
    exact h1.congr fun v w573381 => (h2 v w573381).2
  · refine (((((w322132 p (w718683 (w221971 (some k.1.1) + w221971 (some k.1.2)) 0).w367541).mul (w136914 (some k.1.1) (some k.1.2))).v121055
      ((w322132 p (w718683 (w221971 (some k.1.1)) 0).w367541).mul (w674330 k.1.1))).v121055
      ((w322132 p (w718683 (w221971 (some k.1.2)) 0).w367541).mul (w674330 k.1.2))).w040872 (2 * Real.pi * I)⁻¹).mono.congr fun v w573381 => ?_
    have w464246 := fun q => ((w410163 g M hM).1 q v w573381).1
    have s : v541060 v (w689064 M p v) (fun u => u k + v034202 M u k) (w532075 M v p k) := (v541060.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 g => ℂ) k).analyticAt v, rfl⟩ ⟨w464246 k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, w532075, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => v034202 M u q) fun q => (w464246 q).differentiableAt]
        rfl)
    have x := ((v541060.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => w579870 w664351 w410163 hM p (w718683 k 0).f w573381
    have a1 := n1 v w573381 k.1.1
    have a2 := n1 v w573381 k.1.2
    have a3 := ne v w573381 (some k.1.1) (some k.1.2) 0
    have b := n0 v w573381
    have y := ((H (w221971 (some k.1.1) + w221971 (some k.1.2))).v964276 ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + v034202 M u k))
      ((nb v w573381).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((w410163 g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + v034202 M v k)) = _ := ((w410163 g M hM).2.2 v w573381).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : w541248 g → w300491 g := fun v => of fun k l => 2 * Real.pi * I * w879939 p fun i j => w385834 M 0 0 (w392929 M v i j k l) v / w744651 M v
    refine ⟨fun v => fromBlocks (-ρ p v) (w732858 p) (β v) (ρ p v)ᵀ, ?_, fun v w573381 i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(w773124 p i j).v480196.mono, v921748.const _, ((w322132 p fun a b => (w718683 0 0).w437510 a b i j).w040872 _).mono, (w773124 p j i).mono]
    have h1 := nonsing_inv_mul _ (w523663 v w573381).isUnit
    have h2 := mul_nonsing_inv _ (w523663 v w573381).isUnit
    have h3 : (w469781 M v)⁻¹ᵀ * (w469781 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (w469781 M v)ᵀ * (w469781 M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : w300491 g, (w469781 M v)ᵀ * ((w469781 M v)⁻¹ᵀ * X * (w469781 M v)⁻¹) * w469781 M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have w239445 : (2 * Real.pi * I : ℂ) • v817012 M v = (w469781 M v)ᵀ * h v * w469781 M v := by
      simp only [h, v674267, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, w702381 M v i j]
    have w292593 : w933418 v (w689064 M p v) sym ((w469781 M v)⁻¹ * w732858 p * (w469781 M v)⁻¹ᵀ) := fun i j => ⟨w339855 i j v, by
      rw [← w809892 (X := _ * _ * _) (by simp [transpose_mul, w625279, Matrix.mul_assoc])]
      change _ = sym (w689064 M p v) i j
      generalize w689064 M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 g => ℂ) _).fderiv Δ⟩
    have w797778 : w933418 v (w689064 M p v) (fun u => (2 * Real.pi * I : ℂ) • v817012 M u) ((w469781 M v)ᵀ * (β v + h v * w732858 p * h v) * w469781 M v) := by
      have f := (w718683 0 0).f
      have hH := w555021 w664351 w573381
      let D : w300491 g := of fun k l => w879939 p fun i j => w385834 M 0 0 (fun u => w187560 M v i j u * (u k * u l)) v / w744651 M v
      have e : (2 * Real.pi * I : ℂ) • ((w469781 M v)⁻¹ᵀ * D * (w469781 M v)⁻¹) = β v + h v * w732858 p * h v := by
        ext k l
        have c := fun z i j => w689460 w664351 (w777558 w664351 z) (w288832 (M := M) w664351 v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, w385834 M 0 0 (fun u => w187560 M v i j u * (u a * u b)) v / w744651 M v * (w469781 M v)⁻¹ a k) *
            (w469781 M v)⁻¹ b l = w385834 M 0 0 (w392929 M v i j k l) v / w744651 M v + (v674267 M v i l * v674267 M v k j + v674267 M v j l * v674267 M v k i) := by
          intro i j
          have b := n0 v w573381
          have r : ∀ b, ∑ a, w385834 M 0 0 (fun u => w187560 M v i j u * (u a * u b)) v * (w469781 M v)⁻¹ a k =
              w385834 M 0 0 (fun u => w187560 M v i j u * w951289 M v k u * u b) v := fun b => by
            have := w030235 (M := M) w664351 f w573381 (w689460 w664351 (w288832 (M := M) w664351 v i j) (w057905 w664351 b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← w030235 w664351 f w573381 (w689460 w664351 (w288832 w664351 v i j) (w067082 w664351 M v k)), div_add' _ _ _ b]
          have s := f.v078602 w664351 hH Finset.univ ![1, v674267 M v i k, v674267 M v i l, v674267 M v j k, v674267 M v j l, v674267 M v k l,
            v674267 M v i l * v674267 M v k j + v674267 M v j l * v674267 M v k i]
            (F := ![w392929 M v i j k l, w187560 M v j l, w187560 M v j k, w187560 M v i l, w187560 M v i k, w187560 M v i j, 1]) fun r => by
              fin_cases r
              exacts [w715683 w664351 v _ _ _ _, w288832 w664351 v _ _, w288832 w664351 v _ _, w288832 w664351 v _ _, w288832 w664351 v _ _, w288832 w664351 v _ _,
                w660314 w664351]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, w990314 w664351 w573381 w410163 hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [w744651, ← s]; congr 2; funext u
          simp only [w392929, w187560, Pi.one_apply, w702381 M v j k, w702381 M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((w469781 M v)⁻¹ _ k), w187370, e1]
        rw [w225178, w839791 p (fun j => v674267 M v k j) fun i => v674267 M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((v541060.const _).mul (w747129 w664351 f w573381 w410163 hM p (w689460 w664351 (w057905 w664351 k) (w057905 w664351 l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have w277076 : w933418 v (w689064 M p v) (fun u => (w469781 M u)ᵀ) ((w469781 M v)ᵀ * ((ρ p v)ᵀ + h v * w732858 p)) := fun i j =>
      (w187344 p v w573381 j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, w625279])
    have := ((((w933418.const 1).v208223 w292593 (w933418.const 0) (w933418.const 1)).mul ((w933418.const 1).v208223 (w933418.const 0) w797778 (w933418.const 1))).mul
      ((dA p v w573381).v208223 (w933418.const 0) (w933418.const 0) w277076) i j).2
    rw [w239445, w301241 h1 h2 h3, ← w239445] at this
    exact this

end w299695.P
