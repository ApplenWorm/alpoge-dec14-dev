import P.M99712

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex Filter Topology
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g : ℕ}

theorem w143684 (v : w541248 g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem w625279 (v : w541248 g) : (sym v)ᵀ = sym v := by ext i j; exact w143684 v i j
theorem w809892 {X : w300491 g} (h : Xᵀ = X) : sym (w074208 X) = X := by
  ext i j; simp only [sym, w074208, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem w339855 (i j : Fin g) (v : w541248 g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 g => ℂ) _).analyticAt v

def v541060 (v Δ : w541248 g) (f : w541248 g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace v541060
variable {v Δ : w541248 g} {f h : w541248 g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : v541060 v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : v541060 v Δ f f') (e : f' = h') : v541060 v Δ f h' := e ▸ a
theorem congr (a : v541060 v Δ f f') (e : f =ᶠ[𝓝 v] h) : v541060 v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : v541060 v Δ f f') (b : v541060 v Δ h h') : v541060 v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : v541060 v Δ f f') (b : v541060 v Δ h h') : v541060 v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem v078602 {ι : Type} (s : Finset ι) {F : ι → w541248 g → ℂ} {F' : ι → ℂ} (a : ∀ i, v541060 v Δ (F i) (F' i)) :
    v541060 v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : v541060 v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    v541060 v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem v964276 (a : v541060 v Δ f f') (b : v541060 v Δ h h') (n : h v ≠ 0) :
    v541060 v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end v541060
def w933418 {m n : Type} (v Δ : w541248 g) (F : w541248 g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, v541060 v Δ (fun u => F u i j) (F' i j)
theorem w933418.mul {m n k : Type} [Fintype n] {v Δ : w541248 g} {F : w541248 g → Matrix m n ℂ} {H : w541248 g → Matrix n k ℂ} {F' H'}
    (a : w933418 v Δ F F') (b : w933418 v Δ H H') : w933418 v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (v541060.v078602 _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem w933418.const {m n : Type} {v Δ : w541248 g} (A : Matrix m n ℂ) : w933418 v Δ (fun _ => A) 0 := fun _ _ => v541060.const _
theorem w933418.v208223 {v Δ : w541248 g} {A B C D : w541248 g → w300491 g} {A' B' C' D'} (a : w933418 v Δ A A') (b : w933418 v Δ B B') (c : w933418 v Δ C C')
    (d : w933418 v Δ D D') : w933418 v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem w095599 {n : Type} [Fintype n] [DecidableEq n] {v : w541248 g} {F : w541248 g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem w386523 {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem w933418.v308409 {v Δ : w541248 g} {B : w541248 g → w300491 g} {B'} (b : w933418 v Δ B B') (n : (B v).det ≠ 0) :
    w933418 v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := w095599 fun i j => (b i j).1
  have a : w933418 v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (w095599 (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (w386523 (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : w300491 g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : w300491 g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (v541060.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem w301241 {τ A B A' B' h E ρ ρ' β : w300491 g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : v460876 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : v460876 g ℂ) + (fromBlocks 1 τ 0 1 : v460876 g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : v460876 g ℂ)) * (fromBlocks A 0 0 B' : v460876 g ℂ) +
      (fromBlocks 1 τ 0 1 : v460876 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : v460876 g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : v460876 g ℂ) =
    (fromBlocks 1 τ 0 1 : v460876 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : v460876 g ℂ) * (fromBlocks A 0 0 B' : v460876 g ℂ) *
      (fromBlocks (-ρ) E β ρ' : v460876 g ℂ) := by
  have w475049 : ∀ X : w300491 g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have w303567 : ∀ X : w300491 g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, w475049, w303567, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure w090445 (M : ℕ) (μ : (w217210 g → ℂ) → w541248 g → ℂ) : Prop where
  f : w075604 μ
  w630743 : ∀ i, v921748 (w353116 M) 1 fun v => μ (w951289 M v i) v / w744651 M v
  w367541 : ∀ i j, v921748 (w353116 M) 90 fun v => μ (w187560 M v i j) v / w744651 M v
  w030712 : ∀ i j k, v921748 (w353116 M) 90 fun v => μ (w850106 M v i j k) v / w744651 M v
  w437510 : ∀ i j k l, v921748 (w353116 M) 90 fun v => μ (w392929 M v i j k l) v / w744651 M v
section
variable (w664351 : w878967)
include w664351
theorem w288832 (v : w541248 g) (i j : Fin g) : w043594 (w187560 M v i j) :=
  w878220 w664351 (w689460 w664351 (w067082 w664351 M v i) (w067082 w664351 M v j)) (w777558 w664351 _)
theorem w581177 (v : w541248 g) (i j k : Fin g) : w043594 (w850106 M v i j k) :=
  have c := fun z i => w689460 w664351 (w777558 w664351 z) (w067082 w664351 M v i)
  w878220 w664351 (w689460 w664351 (w689460 w664351 (w067082 w664351 M v i) (w067082 w664351 M v j)) (w067082 w664351 M v k))
    (w476676 w664351 (w476676 w664351 (c _ _) (c _ _)) (c _ _))
theorem w715683 (v : w541248 g) (i j k l : Fin g) : w043594 (w392929 M v i j k l) :=
  have c := fun z i j => w689460 w664351 (w777558 w664351 z) (w288832 (M := M) w664351 v i j)
  w878220 w664351 (w878220 w664351 (w689460 w664351 (w288832 w664351 v i j) (w288832 w664351 v k l))
    (w476676 w664351 (w476676 w664351 (w476676 w664351 (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (w777558 w664351 _)
theorem w580064 (w636601 : w718683) (hM : w435135 g M) (c : w529675 g M) : w090445 M (w268332 M c) :=
  ⟨w289422 w664351 M c, fun i => v921748.v910903 (φ := w353116 M) (.inr (.inl (c, i))), fun i j => (w636601 g M hM c i j i i).1,
    fun i j k => (w636601 g M hM c i j k i).2.1, fun i j k l => (w636601 g M hM c i j k l).2.2⟩
theorem w090624 (w075181 : w230998) (w636601 : w718683) (hM : w435135 g M) (k : Fin g → ℤ) (c : w613553 g → ℕ) : w090445 M (w385834 M k c) := by
  obtain ⟨z, -, hz⟩ := w075181 g M k c hM.v585129 hM.v224196
  have t : ∀ {b} {F : w541248 g → w217210 g → ℂ}, (∀ v, w043594 (F v)) → (∀ d, v921748 (w353116 M) b fun v => w268332 M d (F v) v / w744651 M v) →
      v921748 (w353116 M) b fun v => w385834 M k c (F v) v / w744651 M v := fun h1 h2 =>
    (v921748.v078602 Finset.univ fun d => (h2 d).w040872 (z d)).congr fun v w573381 => by
      rw [hz _ (h1 v) v (w555021 w664351 w573381), Finset.sum_div]; simp only [mul_div_assoc]
  have J := w580064 w664351 w636601 hM
  exact ⟨w560035 w664351 hM k c, fun i => t (fun v => w067082 w664351 M v i) fun d => (J d).w630743 i,
    fun i j => t (fun v => w288832 w664351 v i j) fun d => (J d).w367541 i j,
    fun i j k => t (fun v => w581177 w664351 v i j k) fun d => (J d).w030712 i j k,
    fun i j k l => t (fun v => w715683 w664351 v i j k l) fun d => (J d).w437510 i j k l⟩

variable {μ : (w217210 g → ℂ) → w541248 g → ℂ} (f : w075604 μ) {v : w541248 g} (w573381 : v ∈ w583508 g)
include f w573381
theorem w030235 {F : w217210 g → ℂ} (hF : w043594 F) (k : Fin g) :
    μ (fun u => F u * w951289 M v k u) v = ∑ j, μ (fun u => F u * u j) v * (w469781 M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.v078602 w664351 (w555021 w664351 w573381) _ _ fun j => w689460 w664351 hF (w057905 w664351 j)]
  congr 1; funext u
  simp only [w951289, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem w990314 (w410163 : w914625) (hM : w435135 g M) (i j : Fin g) : w385834 M 0 0 (w187560 M v i j) v = 0 := by
  have := (w560035 w664351 hM 0 0).v078602 w664351 (w555021 w664351 w573381) Finset.univ ![1 / 4, -1 / 4]
    fun r => w619067 (M := M) w664351 (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [w247277 w664351 w410163 hM _ w573381, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, w891873, w443299, v306299, w187560, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, w702381 M v i j]; ring
theorem w747129 (w410163 : w914625) (hM : w435135 g M) (p : w612121 g) {F : w217210 g → ℂ} (hF : w043594 F) :
    v541060 v (w689064 M p v) (fun u => μ F u / w744651 M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => w187560 M v q.1 q.2 u * F u) v / w744651 M v)) := by
  have hH := w555021 w664351 w573381
  have e : ∀ u : w217210 g, u ⬝ᵥ sym (w689064 M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * w187560 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * v674267 M v q.1 q.2 := fun u => by
    rw [w689064, w809892 (by simp [transpose_mul, w625279, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, w187560, w951289]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, w075604 μ → ∀ {F}, w043594 F → v541060 v (w689064 M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => w187560 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * v674267 M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.w464246 F hF v hH, by
      have t := fun q : Fin g × Fin g => w689460 w664351 (w288832 (M := M) w664351 v q.1 q.2) hF
      rw [f.w122511 F hF v hH, ← f.v078602 w664351 hH _ _ t, ← f.w040872 _ F,
        ← f.add' hH (w695498 w664351 _ fun q => w689460 w664351 (w777558 w664351 _) (t q)) (w689460 w664351 (w777558 w664351 _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : w744651 M v ≠ 0 := w273378 w410163 hM w573381 0
  refine ((d f hF).v964276 (d (w560035 w664351 hM 0 0) (w660314 w664351)) h0).eq ?_
  have z := w990314 w664351 w573381 w410163 hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / w744651 M v - _ * (_ * (_ * (_ * w744651 M v))) / w744651 M v = _
  change _ - _ / w744651 M v * _ / _ = _
  field_simp; ring
end

end w299695.P
