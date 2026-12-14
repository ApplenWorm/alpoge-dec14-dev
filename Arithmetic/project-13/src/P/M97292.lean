import P.M71539

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w406330

variable {p : ℕ} [Fact p.Prime]

theorem w980481 (σ : Type) [Fintype σ] [DecidableEq σ] : w012146 (1 : Matrix σ σ (v608917 p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (v608917 p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : w080701.w702044 p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold w012146
  rw [key]
  convert (Pi.basisFun (w080701.w702044 p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem w566744 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem w226222 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |w530770 x y - w530770 x' y'| ≤ w225675 x * ε + (w225675 y + ε) * ε := by
  have first : |w530770 x y - w530770 x y'| ≤ w225675 x * ε :=
    (w366186 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (w603083 x))
  have hny : w225675 y' ≤ w225675 y + ε := by
    have := dist_triangle y' y 0
    simp only [w903466.w225675] at *
    linarith
  have second : |w530770 x y' - w530770 x' y'| ≤ (w225675 y + ε) * ε := by
    rw [w044525 x y', w044525 x' y']
    exact (w366186 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((w603083 y').trans hny))
  calc |w530770 x y - w530770 x' y'| = |(w530770 x y - w530770 x y') + (w530770 x y' - w530770 x' y')| := by ring_nf
    _ ≤ |w530770 x y - w530770 x y'| + |w530770 x y' - w530770 x' y'| := abs_add_le _ _
    _ ≤ w225675 x * ε + (w225675 y + ε) * ε := add_le_add first second

end w406330

open w406330 in
theorem w151852 : w406330 := by
  intro w188591 p _ _ W n ζ ξ κ _ _ hex w693142 w592256 A σ _ _ _ _ Z w a b w512847 hw
  obtain ⟨κ₁, l, w023143⟩ := hex.zeta
  obtain ⟨E, hE, w752278⟩ := w592256 (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (v608917 p)))
    (fun i => if i then a else b) w512847 hw fun _ => w980481 σ
  have hG := w023143.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |w530770 (ξ Z w a) (ξ Z w b) - G| ≤
      (w225675 (ξ Z w a) + w225675 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := w752278 ε hε
    have w547871 : ∀ c : σ × Fin n → ℝ≥0, w623087 (w169362 hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (w169362 hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [w693142.base E c hE] at h
      exact (w188591 p W.M fun _ => w169362 hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have w015032 := w547871 a (by simpa using hN true)
    have w271599 := w547871 b (by simpa using hN false)
    have hip : w530770 (w169362 hΦ (ζ E a)) (w169362 hΦ (ζ E b)) = G := by
      rw [w322504.w948989]; exact hG
    have := w226222 (ξ Z w a) (ξ Z w b) _ _ w015032 w271599
    rw [hip] at this
    nlinarith
  have h0 := w566744 (add_nonneg (w603083 _) (w603083 _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end w439130.w906888.w565755.v249888

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w990386

variable {p : ℕ} [Fact p.Prime]

theorem w517104 {L : Type*} [w694147 L] {x y : w560912 L} (h : ∀ ε > 0, w623087 x y ε) : x = y := by
  have le : ∀ {x y : w560912 L}, (∀ ε > 0, w623087 x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact w560912.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem w142793 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → w131897 → ZMod q}
    (hE : w369767 fun ω α => E α ω) (i : τ ↪ σ) : w369767 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (w080701.w904530 f hf)

theorem w145963 {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (v608917 p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : w012146 M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (w080701.w702044 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold w012146
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end w990386

open w990386 in
theorem w267310 : w990386 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a w512847 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let w298886 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (v608917 p) := fun b => match b with
    | false => (1 : Matrix σ σ (v608917 p))
    | true => S.map (Int.cast : ℤ → v608917 p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have w410939 : w012146 (S.map (Int.cast : ℤ → v608917 p)) := w145963 i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have w867806 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], w012146 (1 : Matrix ρ ρ (v608917 p)) :=
      fun {ρ} _ _ =>
    w145963 (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, w305471⟩ := tr Z w L b w512847 hw fun b => by cases b; exacts [w867806, w410939]
  have w952469 : w369767 fun ω k => E (i k) ω := w142793 hE i
  have w002935 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : w369767 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert w952469 using 3 with ω k
    exact congrFun (congrFun w002935 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (v608917 p)) a' hE hU w867806
  rw [w002935, rule.base _ a' w952469, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have w527294 : S.map (Int.cast : ℤ → v608917 p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine w517104 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := w305471 (ε / 2) (half_pos hε)
  have h0 : w623087 (w169362 hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : w623087 (w169362 hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → v608917 p)) a' := sub.trans pulled
    rw [e, ← w527294]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end w439130.w906888.w565755.v249888

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w791816

variable {p : ℕ} [Fact p.Prime]

theorem w008069 {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (v608917 p))
    (hM : IsUnit M.det) : w012146 M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem w517104 (w188591 : w521680) {M : w322504.{0} (w080701.w702044 p)} {x y : M.F}
    (h : ∀ ε > 0, w623087 x y ε) : x = y := by
  have hx : w775657 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using w560388.w623087.v419109 x le_rfl⟩
  have hy : w775657 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (w188591 p M (fun _ => x)).2.1 x y hx hy

end w791816

open w791816 in
theorem w441513 : w791816 := by
  intro w188591 p _ _ W n ζ ξ κ _ _ _ w693142 hT σ _ _ M a hM hbase A _ _ Z w w512847 hw
  obtain ⟨E, hE, w752278⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) w512847 hw
    (fun b => by cases b
                 · exact w008069 1 (by simp)
                 · exact w008069 M hM)
  have w118672 : ξ E M a = ξ E 1 a := (hbase E hE).trans (w693142.base E a hE).symm
  refine w517104 w188591 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := w752278 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [w118672] at top
  simpa using (top.symm.trans bot)

end w439130.w906888.w565755.v249888

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (w623087 w287216 w816164)

namespace w721124

variable {p : ℕ} [Fact p.Prime]

def w048230 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (w080701.w702044 p)ˣ) :
    Matrix σ σ (v608917 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : w080701.w702044 p) else 1

theorem w011091 {σ : Type} [DecidableEq σ] (t : σ → (w080701.w702044 p)ˣ) :
    w048230 ∅ t = 1 := by
  simp [w048230]

theorem w298888 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (w080701.w702044 p)ˣ) :
    w048230 Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : w080701.w702044 p) := by
  simp [w048230]

theorem w364614 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (w080701.w702044 p)ˣ) : w048230 (insert β s) t =
        w419834 β (t β) (w048230 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [w048230, w419834, hβ]
    · simp [w048230, w419834, Matrix.diagonal_apply_ne _ hα]
  · simp [w048230, w419834, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem w085695 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (w080701.w702044 p)ˣ) :
    w012146 (w048230 s t) := by
  let u : σ → (w080701.w702044 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (w048230 s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (w080701.w702044 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [w048230, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [w048230, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold w012146
  rw [e]
  exact (Pi.basisFun (w080701.w702044 p) σ).linearIndependent.units_smul u

theorem w666648 (lim : w521680) {M : w322504.{0} (w080701.w702044 p)} (N : w816164 M) {y z : M.F}
    (hy : N.w746031 y)
    (s : ℕ → (w080701.w702044 p)ˣ) (h : w775657 p (fun D => w287216 (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => w287216 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => w357961.w560388.w963078 fun a => w816164.w522434 (hy a) _
  rw [fix] at h
  have const : w775657 p (fun _ => y) y := ⟨0, .of_forall fun _ => w623087.v419109 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end w721124

open w721124 in
theorem w403599 : w721124 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (w048230 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [w011091]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, w028350, w796801⟩ := hR.w208618 E β hE
      have h := w796801 (w048230 s t) a (t β) (w085695 s t)
      beta_reduce at h w028350
      rw [ih, ← w364614 hβ] at h
      exact w666648 lim N (w028350 a) _ h
  simpa [w298888] using key Finset.univ

end w439130.w906888.w565755.v249888

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w416202

def w601374 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem w414201 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (w601374 α γ c).det = 1 := by
  have w908846 : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold w601374
  rw [w908846 α, w908846 γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem w189892 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = w601374 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [w601374, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [w601374, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end w416202

theorem w618151 : w416202 := by
  intro hN w253493 hSB p _ _ W n ζ ξ κ hn hp hex w693142 hT hU A σ _ _ _ _ Z w a α γ i χ w713276 w512847 hw w378092
  rw [w416202.w189892]
  refine w253493 hN p W n ζ ξ κ hn hp hex w693142 hT
      (w416202.w601374 α γ ((p : v608917 p) ^ i * χ)) a ?_ ?_ Z w w512847 hw
  · rw [w416202.w414201 w713276]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex w693142 hT hU E a α γ i χ w713276 hE w378092

end w439130.w906888.w565755.v249888

end

end
