module

public import P.M37672

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def v167553 (p : ℕ) : Type := Sub p

abbrev w708722 (p : ℕ) := v167553 p → ℤ → w892617 p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (w892617 p) (v167553 p) (v167553 p) := ⟨fun g ψ => v481252 g 1 ψ⟩
instance : HMul (v167553 p) (w892617 p) (v167553 p) := ⟨fun ψ h => v481252 1 h ψ⟩
instance : Finite (v167553 p) := inferInstanceAs (Finite (Sub p))

def w893595 : w892617 p →ₗ[ZMod p] w892617 p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace v167553
def w231743 (ψ : v167553 p) (t : ℕ × ℕ) : Prop := w263970 t.1 ψ
def v142131 (ψ : v167553 p) : v167553 p := Submodule.map w893595 ψ
def w839332 (ψ : Sub p) (X : w892617 p) : Prop := w280460 ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : v167553 p} {t : ℕ × ℕ} {g : w892617 p}

theorem w064418 (g h g' h' : w892617 p) (U : Sub p) : v481252 g h (v481252 g' h' U) = v481252 (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem w129485 (U : Sub p) : v481252 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem w422388 (g h : w892617 p) (ψ : v167553 p) : g * ψ * h = v481252 g h ψ := (w064418 _ _ _ _ _).trans (by simp)
@[simp] protected theorem v403630 (ψ : v167553 p) : (1 : w892617 p) * ψ = ψ := w129485 ψ
@[simp] protected theorem v642313 (ψ : v167553 p) : ψ * (1 : w892617 p) = ψ := w129485 ψ
theorem w948840 (g h : w892617 p) (ψ : v167553 p) : g * (h * ψ) = (g * h) * ψ := (w064418 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem w282707 (g h : w892617 p) (ψ : v167553 p) : g * (ψ * h) = g * ψ * h := (w064418 _ _ _ _ _).trans (by simp [w422388])
theorem w432082 (g h : w892617 p) (ψ : v167553 p) : ψ * g * h = ψ * (g * h) := (w064418 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem w671503 (X : w892617 p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem w471619 (U : Sub p) (X : w892617 p) : X.adjugate ∈ Submodule.map w893595 U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← w671503 X, ← b, w671503], fun a => ⟨X, a, rfl⟩⟩
theorem w027169 (U : Sub p) (X : w892617 p) : w280460 (Submodule.map w893595 U) X.adjugate ↔ w280460 U X := by
  have k : ∀ Y, w624301 X.adjugate (w893595 Y) = w624301 X Y := fun Y => by
    simp [w504946, w893595, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem w933827 (U : Sub p) : Module.finrank (ZMod p) (Submodule.map w893595 U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective w893595 (Function.LeftInverse.injective (f := w893595) (g := w893595) w671503) U).finrank_eq.symm
theorem v332850 (ψ : v167553 p) : ψ.v142131.v142131 = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext w671503)).trans
    (Submodule.map_id _))
theorem v863064 (ψ : v167553 p) (h : w892617 p) : (ψ * h).v142131 = h.adjugate * ψ.v142131 :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [w893595, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem w231743.left (h : ψ.w231743 t) (hg : g.det ≠ 0) : (g * ψ).w231743 t := H.w920766 hg (by simp) h
theorem w231743.right (h : ψ.w231743 t) (hg : g.det ≠ 0) : (ψ * g).w231743 t := H.w920766 (by simp) hg h
theorem w231743.v179057 (h : ψ.w231743 t) : ψ.v142131.w231743 t := ⟨(w933827 _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((w027169 ψ X.adjugate).1 (by rwa [w671503])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (w471619 ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem w231743.conj (h : ψ.w231743 t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : v167553 p).w231743 t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end v167553

def w778826 (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : w708722 p) (F : v167553 p → w892617 p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : v167553 p, ψ.w231743 t →
    (∀ X, w935909 p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (w624301 X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.v142131 m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : w892617 p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : w892617 p)) m
        ((u : w892617 p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem w405383 {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, w263970 i U → w459807 i y N m₀ c F U) : w778826 (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [v167553.w422388]; exact a.move _ _ (by simp) m X, a.adj _ (v167553.w471619 U),
      fun u m X => by rw [v167553.w422388]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem w716387 (i y : ℕ) (U : Sub p) (X : w892617 p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def w205162 (c : w708722 p) (ψ : v167553 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (w805648 a b d)

noncomputable def w603106 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ w205162 c ψ a b d

noncomputable def w687274 (c : w708722 p) (ψ : v167553 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (w205162 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def w693188 (k : Fin 2) (c : w708722 p) (ψ : v167553 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then w805648 (x.1 + 1 : ℕ) x.2 0
      else w805648 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def w070543 (k : Fin 2) (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * w205162 c ψ a b d

noncomputable def w177813 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-w070543 0 c ψ m₀) * qParam p τ₂ ^ (-w070543 1 c ψ m₀) *
    w603106 c ψ m₀ τ₁ τ₂ * Complex.exp (w687274 c ψ τ₁ τ₂)

noncomputable def w025190 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-w070543 1 c ψ m₀) * w603106 c ψ m₀ τ₁ τ₂ *
    Complex.exp (w687274 c ψ τ₁ τ₂ + w693188 0 c ψ τ₁)

def w582721 : Option (ZMod p) → w892617 p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def w285655 (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  w510283 0 (w582721 l) τ / ModularForm.discriminant τ

def w939442 (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : w892617 p :=
  if k = 0 then vecMulVec u (w582721 l 1) else (vecMulVec u (w582721 l 1)).adjugate

def w220534 (k : Fin 2) (c : w708722 p) (ψ : v167553 p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (w939442 k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : v167553 p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, v167553.w839332 ψ (w939442 k l u) then 10 ^ 6 * N₀ else 0

noncomputable def w659994 (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, w285655 l τ ^ n l
def w461127 (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((w277434 (w582721 l) : ℤ) - p)

noncomputable def w200429 (k : Fin 2) (c : w708722 p) (ψ : v167553 p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * w659994 (w220534 k c ψ + ext k ψ N₀) τ

def w520912 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def w189312 (c : w708722 p) (ψ : v167553 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * w220534 0 c ψ none) * w177813 c ψ m₀ τ₁ τ₂ ^ 24 * (w200429 0 c ψ N₀ τ₁ * w200429 1 c ψ N₀ τ₂) /
    (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀

def w274780 (c : w708722 p) (ψ : v167553 p) (m₀ w245120 : ℕ) : ℤ :=
  w461127 (w220534 0 c ψ) - 24 * w070543 0 c ψ m₀

noncomputable def w378477 (k : Fin 2) (c : w708722 p) (ψ : v167553 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * w070543 k c ψ m₀ - w461127 (w220534 k c ψ + ext k ψ N₀) - p * w520912 c ψ m₀

noncomputable def w806003 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (w012249 p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (w900210 p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * w205162 c ψ a b d).toNat

noncomputable def w793129 (F : v167553 p → w892617 p → ℍ → ℂ) (ψ : v167553 p) (Y : w892617 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def w335448 (c : w708722 p) (ψ : v167553 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure w699184 (c : w708722 p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : v167553 p → Fin r → Fin r → w012249 p)
    (R : v167553 p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : v167553 p, ψ.w231743 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
    R ψ τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂
  w898346 : ∀ ψ : v167553 p, ψ.w231743 t → ∀ k, w378477 k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : v167553 p, ψ.w231743 t → ∃ G : MvPowerSeries (Fin 2) (w012249 p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * w806003 c ψ m₀)

def w228006 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : w708722 p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  w778826 t N₀ m₀ c F → (∀ ψ : v167553 p, ψ.w231743 t → ∀ k, w378477 k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, w699184 c m₀ N₀ t A r b β n m R
def w307607 : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : w708722 p) F, 37 ≤ p → t ≠ 0 →
  w778826 t N₀ m₀ c F → ∀ ψ : v167553 p, ψ.w231743 t → w378477 1 c ψ m₀ N₀ = w378477 0 c ψ.v142131 m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), w378477 0 c (g.1 * ψ) m₀ N₀ = w378477 0 c ψ m₀ N₀

end w461327.E
