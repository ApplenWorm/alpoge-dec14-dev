import P.M60356

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}

def w534652 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a b,
    w369767 (fun ω α => Z α ω) → w012146 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def w736196 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p))
    (t : ℝ≥0) a, w369767 (fun ω α => Z α ω) → w012146 w → ξ Z w (t • a) = t • ξ Z w a

def w046421 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) a b, w369767 (fun ω α => Z α ω) → w012146 w →
    w530770 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n κ x y * b y

def w516118 (ξ : w672285 W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) (i : τ ↪ σ) a, w369767 (fun ω α => Z α ω) → w012146 w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def w547288 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a,
    w369767 (fun ω α => Z α ω) → w012146 w → v645707 (ξ Z w a)

def w915736 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) a
    (u : σ → v608917 p), w369767 (fun ω α => Z α ω) → w012146 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def w643152 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) a (α γ : σ) (i : ℕ) (χ : v608917 p), α ≠ γ → w369767 (fun ω α => Z α ω) →
        w012146 w →
    (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : v608917 p) ^ i * χ) • w γ)) a = ξ Z w a

def w958844 (ξ : w672285 W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → w131897 → ZMod (p ^ n))
      (v : Matrix Unit A (v608917 p)) (j : Fin n),
    w369767 (fun ω α => Z α ω) → w369767 (fun ω α => Z' α ω) → w012146 v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω)

def w846462 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : w080701.w702044 p) :
    Matrix Unit (A ⊕ B) (v608917 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : v608917 p) ^ c * WittVector.teichmuller p t else 0

def w492574 (ξ : w672285 W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (v608917 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → w131897 → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (v608917 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), w369767 (fun ω α => Z α ω) →
        (∀ i, w012146 (L i)) →
    ∃ E : B → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tov747052.Hom W.M.tov747052) (hΦ : w322504.w289513 Φ) (hΨ : w322504.w289513 Ψ),
        (∀ y, w169362 hΦ (w169362 hΨ y) = y) ∧ ∀ i,
            w623087 (w169362 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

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

def w924238 : Prop := w134372 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  w492574 ξ (1 : Matrix B B (v608917 _)) ∧ ∀ g h : Matrix B B (v608917 _), w492574 ξ g → w492574 ξ h →
      w492574 ξ (g * h)

def w516558 : Prop := w134372 fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (v608917 p)), (∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) → w492574 ξ g → w492574 ξ h

def w550080 : Prop := w134372 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → w492574 ξ (Matrix.transvection a b (c : v608917 p))

def w122698 : Prop := w134372 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (w080701.w702044 p)ˣ), w492574 ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : w080701.w702044 p))))

def w357172 : Prop := w434613 → w134372 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (v608917 p)), g.det = 1 → w492574 ξ g) →
      w987148 ξ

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

def w365421 : Prop := w521680 → w134372 fun _ ξ _ => w987148 ξ → w534652 ξ ∧ w736196 ξ

def w406330 : Prop := w521680 → w134372 fun _ ξ κ => w987148 ξ → w046421 ξ κ

def w990386 : Prop := w521680 → w134372 fun _ ξ _ => w987148 ξ → w516118 ξ

def w661221 : Prop := w521680 → w134372 fun _ ξ _ => w987148 ξ → w547288 ξ

def w791816 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (v608917 p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)),
      w369767 (fun ω α => Z α ω) → w012146 w → ξ Z (M * w) a = ξ Z w a

def w721124 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a
      (t : σ → (w080701.w702044 p)ˣ),
    w369767 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : w080701.w702044 p)) a = ζ E a

def w651431 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (u : σ → v608917 p),
    w369767 (fun ω α => E α ω) → (∀ α, (p : v608917 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def w415993 : Prop := w521680 → w791816 → w721124 → w651431 →
  w134372 fun _ ξ _ => w987148 ξ → w915736 ξ

def w821288 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ _ => w987148 ξ →
    w915736 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : v608917 p), α ≠ γ →
    w369767 (fun ω α => E α ω) → (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (v608917 p)).updateRow α (Pi.single α (1 : v608917 p) + ((p : v608917 p) ^ i * χ) •
        (Pi.single γ (1 : v608917 p) : σ → v608917 p))) a = ζ E a

def w416202 : Prop := w521680 → w791816 → w821288 → w134372 fun _ ξ _ =>
    w987148 ξ → w915736 ξ →
  w643152 ξ

end w439130.w906888.w565755.v249888

end

end

noncomputable section
namespace w439130.w906888.w565755.v249888
open w439130.w906888

theorem w012219 (mul : w924238) (congr : w516558) (w514042 : w550080)
    (sc : w122698)
    (fin : w357172) : w932736 := by
  intro w395860 frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (w395860 p n B (fun g => w492574 ξ g) (fun a b c hab => w514042 p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem w206347 (w117607 : w365421) (gram : w406330) (sub : w990386) (normal : w661221)
    (w645201 : w791816)
    (w742607 : w721124) (one : w651431) (unit : w415993) (w599068 : w821288)
    (w381272 : w416202) :
    w495261 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : w915736 ξ := unit lim w645201 w742607 one p W n ζ ξ κ hn hp ex rule tr
  have as : w534652 ξ ∧ w736196 ξ := w117607 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.w163620, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    w381272 lim w645201 w599068 p W n ζ ξ κ hn hp ex rule tr u⟩

end w439130.w906888.w565755.v249888

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w924238

variable {p : ℕ} [Fact p.Prime] {W : w080701.w630197 p} {n : ℕ}

theorem w101521 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (v608917 p)}
    {g : Matrix B B (v608917 p)}
    (hL : w012146 L) (hg : IsUnit g.det) : w012146 (L * g) := by
  set r : v608917 p →+* w080701.w702044 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold w012146
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem w785217 (x : W.M.F) : w169362 (w322504.w289513.v011996 W.M) x = x := w560912.ext (funext fun _ => rfl)

theorem w023657 {φ ψ : W.M.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) (hψ : w322504.w289513 ψ)
    (x : W.M.F) :
    w169362 (hφ.comp hψ) x = w169362 hψ (w169362 hφ x) := w560912.ext (funext fun _ => rfl)

theorem w967119 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : w623087 x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem w503970 {x y z : W.M.F} {c c' : ℝ} (h : w623087 x y c) (h' : w623087 y z c') :
    w623087 x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem w188206 (ξ : w672285 W n) {B : Type} [Fintype B] [DecidableEq B] :
    w492574 ξ (1 : Matrix B B (v608917 p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a w512847 _ => ⟨Z, w512847, fun ε hε => ?_⟩⟩
  refine ⟨v747052.Hom.v011996 _, v747052.Hom.v011996 _, w322504.w289513.v011996 W.M, w322504.w289513.v011996 W.M,
      fun y => by rw [w785217, w785217],
    fun i => ?_⟩
  rw [w785217, Matrix.mul_one]
  exact w967119 _ hε.le

theorem w520627 (ξ : w672285 W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (v608917 p)}
    (hg : w492574 ξ g) (hh : w492574 ξ h) : w492574 ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a w512847 hL => ?_⟩
  obtain ⟨w730869, w515585, w902915⟩ := hh.2 Z (fun i => L i * g) a w512847 (fun i => w101521 (hL i) hg.1)
  obtain ⟨w349106, w109029, w571971⟩ := hg.2 w730869 L a w515585 hL
  refine ⟨w349106, w109029, fun ε hε => ?_⟩
  obtain ⟨w025092, w747211, w332689, w107674, w523154, w760635⟩ := w902915 (ε / 2) (half_pos hε)
  obtain ⟨w147516, w379273, w482167, w787331, w320661, w651276⟩ := w571971 (ε / 2) (half_pos hε)
  refine ⟨w025092.comp w147516, w379273.comp w747211, w482167.comp w332689, w107674.comp w787331, fun y => ?_, fun i => ?_⟩
  · rw [w023657 w107674 w787331, w023657 w482167 w332689, w320661, w523154]
  · have step := w503970 ((w560388.w088271 w332689).2 (w651276 i)) (w760635 i)
    rw [add_halves, ← w023657 w482167 w332689, Matrix.mul_assoc] at step
    exact step

end w924238

theorem w852612 : w924238 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨w924238.w188206 ξ, fun _ _ hg hh => w924238.w520627 ξ hg hh⟩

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

namespace w516558

variable {p : ℕ} [Fact p.Prime]

theorem w492250 {n : ℕ} (hn : 0 < n) {x y : v608917 p}
    (hxy : (p : v608917 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : v608917 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem w790418 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (v608917 p)}
    (hgh : ∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => w492250 hn (hgh a b)

theorem w736178 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (v608917 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem w101521 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (v608917 p)}
    {g : Matrix B B (v608917 p)}
    (hL : w012146 L) (hg : IsUnit g.det) : w012146 (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← w736178]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold w012146
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem w547249 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (v608917 p))
    {g h : Matrix B B (v608917 p)}
    (hgh : ∀ a b, (p : v608917 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : v608917 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end w516558

open w516558 in
theorem w240892 : w516558 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨w557112, w399197⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a w512847 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, w736178, ← w790418 hn hgh,
        ← w736178]
    exact (w557112.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, w752278⟩ := w399197 Z L a w512847 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, w557215⟩ := w752278 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) w512847 (w101521 (hL i) w557112)
        (w547249 (L i) hgh)
    have hi : w623087 (w169362 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := w557215 i
    rw [hc] at hi
    exact hi

end w439130.w906888.w565755.v249888

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w080701 w439130.w906888

private theorem w895719 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

private def w628101 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem w363936 : w550080 := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x w512847 hL
  have hE : w369767 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => w628101 hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← w895719]
      rfl
    rw [key]
    exact w063112.w523873 w512847 _
  have w759487 : ∀ y, w560388.w169362 (w322504.w289513.v011996 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨v747052.Hom.v011996 _, v747052.Hom.v011996 _, w322504.w289513.v011996 _, w322504.w289513.v011996 _,
    fun y => by rw [w759487, w759487], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) w512847 hE (hL i)
  rw [w895719] at hp
  rw [w759487]
  convert w560388.w623087.v419109 (ξ Z (L i * Matrix.transvection a b (c : v608917 p)) (x i)) hε.le using 2

end w439130.w906888.w565755.v249888

end

end
