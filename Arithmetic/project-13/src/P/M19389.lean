import P.M71539

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w122698

variable {p : ℕ} [Fact p.Prime]

theorem w935803 {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (w080701.w702044 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : w080701.w702044 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem w416043 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (w080701.w702044 p)ˣ)
    (w : Matrix σ A (v608917 p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : w080701.w702044 p))) =
        w419834 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, w419834, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem w002208 {W : w080701.w630197 p} (u : (w357961.w560388.v879065 W.M)ˣ) :
    ∃ (Φ : W.M.tov747052.Hom W.M.tov747052) (hΦ : w322504.w289513 Φ), ∀ x, w169362 hΦ x =
        w357961.w560388.w287216 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := w322504.w353791 u
  exact ⟨Φ, hΦ, fun x => w560912.ext (funext
      fun s => by rw [w357961.w560388.w465441, w357961.w560388.w769543, app])⟩

theorem w881325 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end w122698

open w122698 in
theorem w985189 : w122698 := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨w935803 l t, fun Z I τ _ _ L a w512847 hL => ⟨Z, w512847, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, w755041⟩ := rule.w208618 Z l w512847
  choose c hc using fun i => w755041 (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => w881325 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, w609280⟩ := w002208 (N.tor p D (w717125 D t))
  obtain ⟨Ψ, hΨ, w539238⟩ := w002208 (N.tor p D (w717125 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [w539238, w609280, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [w609280, w416043]
    exact (hD.1 i).mono (hD.2 i)

end w439130.w906888.w565755.v249888

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)
open w357961.w080701 (w369767 w904530)

namespace w357172

def w926686 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem w574832 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((w926686 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [w926686]

theorem w833769 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (w926686 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [w926686]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [w926686, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem w054745 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (v608917 p)} (hM : w012146 M) :
        w012146 (M * (w926686 i).map (Int.cast : ℤ → v608917 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (w080701.w702044 p) (w080701.w702044 p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (w080701.w702044 p) (w080701.w702044 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (w926686 i).map (Int.cast : ℤ → v608917 p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, w833769]
  rw [h]
  exact hM

theorem w101521 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (v608917 p)} {w : Matrix σ A (v608917 p)}
    (hL : w012146 L) (hw : w012146 w) : w012146 (L * w) := by
  let f : v608917 p →+* w080701.w702044 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end w357172

open w357172 in
theorem w864762 : w357172 := by
  intro w249014 p _ _ W n ζ ξ κ _ _ _ rule w727026 A σ I τ _ _ _ _ _ _ Z w L a w512847 hw hL
  classical
  obtain ⟨i, g, w557112, hg⟩ := w249014 p A σ w hw
  obtain ⟨V, w259312, -, -⟩ := rule.w215328 (B := Unit) Z Z w512847 w512847
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (v608917 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (v608917 p) := (w926686 i).map (Int.cast : ℤ → v608917 p)
  let Q : Matrix A (A ⊕ Unit) (v608917 p) :=
      (w926686 (Function.Embedding.refl A)).map (Int.cast : ℤ → v608917 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, w557112]
  have w676923 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, w833769]
      simp [g', e, P, Matrix.mul_apply, w926686, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, w926686, (hg α).1]
  obtain ⟨-, w495259⟩ := w727026 g' hdet'
  obtain ⟨E, hE, w752278⟩ := w495259 (Sum.elim Z V) (fun j => L j * P) a w259312 fun j =>
      w054745 i (hL j)
  have hsub : w369767 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (w904530 (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := w752278 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have w745764 : (fun α ω => ∑ β, ((w926686 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact w574832 i (fun β => E β ω) α
  have w005286 : (fun ω α => ∑ β, ((w926686 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact w574832 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((w926686 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact w574832 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have w577773 : (fun ω l => ∑ β, ((w926686 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact w574832 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (w926686 i) (L j) (a j) hE (by rw [w005286]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (w926686 (Function.Embedding.refl A)) (L j * w) (a j) w259312
    (by rw [w577773]; exact w512847) (w101521 (hL j) hw)
  rw [w745764] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← w676923, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end w439130.w906888.w565755.v249888

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888

def w166246 : Prop := w521680 → w791816 → w721124 →
    w134372 fun {p} _ _ _ {n} ζ ξ _ =>
  w987148 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : w080701.w702044 p), α ≠ γ → w369767 (fun ω α => E α ω) →
        (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (v608917 p)).updateRow α
      (Pi.single α (1 : v608917 p) + ((p : v608917 p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : v608917 p) : σ → v608917 p)))
      a = ζ E a

def w413537 : Prop := w521680 → w365421 → w990386 → w406330 → w791816 → w721124 →
    w166246 →
  w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (u : σ → v608917 p),
    w369767 (fun ω α => E α ω) → (∀ α, (p : v608917 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end w439130.w906888.w565755.v249888

end

end

noncomputable section
namespace w439130.w906888.w565755.v249888
open w439130.w906888

theorem w057358 (w117607 : w365421) (gram : w406330) (sub : w990386) (w645201 : w791816)
    (w742607 : w721124) (w845055 : w166246) (one : w413537) :
        w651431 :=
  fun lim => one lim w117607 sub gram w645201 w742607 w845055

theorem w480264 (w117607 : w365421) (gram : w406330) (sub : w990386) (normal : w661221)
    (w645201 : w791816)
    (w742607 : w721124) (w845055 : w166246) (one : w413537)
    (unit : w415993)
    (w599068 : w821288) (w381272 : w416202) : w495261 :=
  w206347 w117607 gram sub normal w645201 w742607
    (w057358 w117607 gram sub w645201 w742607 w845055 one) unit w599068 w381272

end w439130.w906888.w565755.v249888

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

private theorem w517104 (lim : w521680) {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w080701.w702044 p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, w623087 x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => w623087.v419109 x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem w266286 {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w080701.w702044 p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : w623087 x y c) : w623087 (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w903466.v720974, w903466.v720974]
    exact w623087.v419109 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [w560912.w927538 ht, w560912.w927538 ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem w980481 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    w012146 (1 : Matrix σ σ (v608917 p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (v608917 p)) α l).coeff 0) = fun α =>
      Pi.basisFun (w080701.w702044 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold w012146
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem w610244 : w365421 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b w512847 hw => ?_, fun {A σ} _ _ _ Z w t a w512847 hw => ?_⟩
  · obtain ⟨E, hE, w305471⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] w512847 hw
      fun _ => w980481
    refine w517104 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := w305471 ε hε
    have n0 := hN 0
    have n1 := hN 1
    have w570428 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 w570428
    rw [w169362, w322504.w127528] at w570428
    have := w570428.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, w305471⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] w512847 hw
      fun _ => w980481
    refine w517104 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := w305471 ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [w169362, w322504.w919229] at n1
    have := n1.symm.trans (w266286 t n0)
    exact this.mono (by nlinarith)

end w439130.w906888.w565755.v249888

end

end
