import P.M03304
import P.M74775
import P.M67010
import P.M64180
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.P
open Matrix Complex Filter Topology w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H
open w581521.w234091 (v778588 SL)
open w581521.w234091.w801962 (w636601)
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382 v027078 w686464 w201046 w494863 w156724 w085891)
variable {D : w063846} (c : w122178 D) (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) {x y : w295602 D.n ℝ} {g : w427199 D.n ℝ} {α β : w427199 D.n ℚ} {k : ℕ}
  {f f' : w295602 D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → w295602 D.n ℝ → ℂ}

theorem w879997 (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : w636601 c f y = w636601 c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [w636601, w636601, e y hy, this.fderiv_eq]
theorem w307282 (F : Fin (c.N + 1) → w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : v778588 c F y = (of fun i => w636601 c (F i) y).det := rfl
theorem w072504 (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : v778588 c F y = v778588 c F' y :=
  congrArg det (congrArg of (funext fun i => w879997 c (e i) hy))
theorem w425014 (h : D.v463352 D α) : w379299 D (w343542 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.w984431 h).1.1), L.w381899 h.2.2⟩, h.2.2.2⟩
theorem w243898 (α : w427199 D.n ℚ) : (w343542 α).map ofReal = v083616 α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem w640331 (h : D.v463352 D α) (hx : x ∈ D.X) : v481252 D α x ∈ D.X := h.2.2.2 x hx
theorem w873907 (α β : w427199 D.n ℚ) (x : w295602 D.n ℝ) : v481252 D (α * β) x = v481252 D α (v481252 D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem w728465 (α β : w427199 D.n ℚ) : v083616 (α * β) = v083616 α * v083616 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem w028910 (γ : w473129 D.n) : v728589 (w430843 γ) k f = w964983.v276258 D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.w825404 b x ^ k) (congrFun (v286093.w555126 γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w854350 {M : ℕ} {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} (w : v568754.w654877 D M θ k) (i : κ) : D.w387038 M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem w233756 {M : ℕ} (h : D.w387038 M k f) (n : ℕ) : D.w387038 M (n * k) fun x => f x ^ n :=
  ⟨(w902096 D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem w215508 {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem w766485 {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem w165817 (wo : v783488.w580855) {M : ℕ} (h : ∀ i, D.w387038 M k (F i)) : D.w387038 M ((c.N + 1) * k + 1) (v778588 c F) := wo D c M k F h

section
include cn
theorem w692588 (a : w379299 D g) (hy : y ∈ D.X) : D.w825404 (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.w825404 (g' * g.map ofReal) y = D.w825404 g' (g *ᵥ y) * D.w825404 (g.map ofReal) y :=
  ((cn D).1 _ (w556210 a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem w542547 (h : D.v463352 D α) (hy : y ∈ D.X) : D.w825404 (v083616 α) y ≠ 0 := w243898 α ▸ (w692588 cn (w425014 h) hy).1
theorem w011665 (h : D.v463352 D β) (hx : x ∈ D.X) : v728589 (α * β) k f x = v728589 β k (v728589 α k f) x := by
  have := (w692588 cn (w425014 h) hx).2 (v083616 α)
  rw [w243898] at this
  rw [v728589, v728589, v728589, w873907, w728465, this, mul_pow, div_div]; rfl
theorem w666471 {M : ℕ} {γ : w473129 D.n} (h : D.w387038 M k f) (i : γ ∈ D.w499190 M) (hx : x ∈ D.X) : w964983.v276258 D γ k f x = f x := by
  rw [w964983.v276258, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (w733844 cn (v783488.w851393.w206181 i) hx).1)
end

include hc ce
theorem v511422 (a : w379299 D g) (hy : y ∈ D.X) {A : w427199 c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.w825404 (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := w556210 a.1
  have ga := w427751 a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have w694113 : ∀ η w, D.w046811 D.y₀ *ᵥ η = I • η →
      v027078 D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = v027078 D η (c.B *ᵥ w) := fun η w e0 => by
    have f := v783488.w505966.v761929 c hc ce h e0
    have f' : D.w046811 (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := v783488.w851393.w579066 (E := (D.w046811 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) v783488.w851393.w096610
      (v783488.w851393.w778835 D.mem) (v783488.w851393.shift (w085891 c v)) (w085891 c w)
    have z' : ∀ x, v027078 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← w494863, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, v027078 D (g' *ᵥ s) (g' *ᵥ t) = v027078 D s t := fun s t => by
      rw [w156724, L.w954675.w825663 u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← v783488.w851393.w617225 f', ← w201046, h1, h2, w201046, v783488.w851393.w617225 f]
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := v099498 c hc ce w350410
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.v132842 D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.v132842 D.y₀ + (1 - D.v132842 D.y₀))ᵀ * w825663 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = w825663 D.L ℂ := w307637 fun u x => by
    have b : ∀ s w, v027078 D (D.v132842 D.y₀ *ᵥ s) (c.B *ᵥ w) = v027078 D s (c.B *ᵥ w) := fun s w => by
      rw [← w201046, v783488.w851393.w669798 (w085891 c w)]
    have a := w694113 _ (G *ᵥ x) (v783488.w851393.w366738 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← w156724, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = v027078 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, w201046, v783488.w851393.w617225 (v783488.w851393.w366738 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [w063846.w825404, v783488.w309628.w929001 c h]
  exact mul_right_cancel₀ (w084195 D.mem) (this.trans (one_mul _).symm)

theorem w705186 (a : w379299 D g) (hy : y ∈ D.X) : ∃ T : w427199 c.N ℂ, D.w825404 (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.w750543 h → ∃ r, ∀ f, D.w750543 f →
      w636601 c (fun x => h x * f (g *ᵥ x)) y = w636601 c f (g *ᵥ y) ᵥ* w683382 (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := v099498 c hc ce (a.2 y hy)
  obtain ⟨m1, w066881, -⟩ := c.bij.2 y hy
  have w277076 := w107538 c hc ce a m1 (G := G) (by rw [w066881]; exact g1)
  rw [w066881] at w277076
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← w595873 a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, w232268 hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at w277076 e
  have d := fun f (a : D.w750543 f) y hy => (((w733708 c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, v511422 c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (v783488.w505966.w869811 (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [w066881]; exact d f o' _ (a.2 y hy)) w277076)
  rw [w636601, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v w573381 => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v w573381).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, w066881, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem w505257 (a : w379299 D g) (hy : y ∈ D.X) (o : D.w750543 f) (o' : ∀ i, D.w750543 (F i)) :
    v778588 c (fun i x => f x * F i (g *ᵥ x)) y * D.w825404 (g.map ofReal) y = f y ^ (c.N + 1) * v778588 c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := w705186 c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [w307282, w307282, show (of fun i => w636601 c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => w636601 c (F i) (g *ᵥ y)) * w683382 (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, w686464, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => w636601 c (F i) (g *ᵥ y)).det * j

include cn
theorem w367182 (hy : y ∈ D.X) (o : D.w750543 f) (o' : ∀ i, D.w750543 (F i)) :
    v778588 c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * v778588 c F y := by
  have := w505257 c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, w827375 cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem w891053 (h : D.v463352 D α) (k : ℕ) : D.w750543 fun x => 1 / D.w825404 (v083616 α) x ^ k :=
  w065635 (f := fun _ => 1) ((w902096 D).one_mem).1 (w006277 cn _).1 (fun _ => w542547 cn h) k
theorem w147461 (h : D.v463352 D α) (hy : y ∈ D.X) (o : ∀ i, D.w750543 (F i)) :
    v778588 c (fun i => v728589 α k (F i)) y = v728589 α ((c.N + 1) * k + 1) (v778588 c F) y := by
  have := w505257 c hc ce (w425014 h) hy (w891053 cn h k) o
  have j := w542547 cn h hy
  rw [w243898] at this
  rw [w072504 c (F := fun i => v728589 α k (F i)) (F' := fun i x => 1 / D.w825404 (v083616 α) x ^ k * F i (w343542 α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, v728589, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem w476118 (lv : w581521.F.w249175) (wo : v783488.w580855) (sl : SL) {C : D.v410370} (w : v568754.w654877 D 3 (C.θ 3) k) (h : D.v463352 D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.w387038 M k (v728589 α k (w456816 C i))) ∧ ∀ a, D.w387038 M (k * ((c.N + 1) * k + 1)) (w128421 C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.w387038 (3 * M) k (w456816 C i) := fun i => w995273 lv (dvd_mul_right _ _) (w854350 w i)
  have a2 : ∀ i, D.w387038 (3 * M) k (v728589 α k (w456816 C i)) := fun i => w995273 lv (dvd_mul_left _ _) (s k (w456816 C i) (w854350 w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.w387038 (3 * M) k ((w456816 C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := w186267 (w165817 c wo (w215508 _ a3 (a2 a.2.2) a.2.1)) (w233756 (w165817 c wo a3) (k - 1))
  rw [w766485 w.1]
  unfold w128421
  exact this

omit c in
theorem w221899 (lv : w581521.F.w249175) (wo : v783488.w580855) (sl : SL) : w989057 := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := w476118 c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (w072504 c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, w011665 cn h hy, w028910, v728589, v728589, 
        w666471 cn (f := w456816 C a.2.2) (w854350 w _) i (w640331 h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (v783488.w851393.w206181 i)
  have t : ∀ i, ∀ y ∈ D.X, w456816 C i y = v728589 (w430843 γ) k (w456816 C i) y := fun j y hy => by
    rw [w028910]; exact (w666471 cn (w854350 w j) i hy).symm
  have e1 := w147461 c hc ce cn (k := k) (F := w456816 C ∘ a.1) g hx fun _ => (w854350 w _).1.1
  have e2 := w147461 c hc ce cn (k := k) (F := Function.update (w456816 C ∘ a.1) a.2.1 (v728589 α k (w456816 C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.w750543 f).2 ⟨(a1 _).1.1, fun _ _ => (w854350 w _).1.1⟩)
  rw [w128421, (w072504 c (F := w456816 C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (w072504 c (F := Function.update (w456816 C ∘ a.1) a.2.1
    (v728589 (α * w430843 γ) k (w456816 C a.2.2))) (fun j y hy => ?_) hx).trans e2, w028910, w028910, w964983.v276258, w964983.v276258,
    w964983.v276258, w128421, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, w011665 cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end w581521.w624951.P
