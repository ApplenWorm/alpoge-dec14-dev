import P.M32929
import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open L (w954675)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  w173738 : IsNonarchimedean ν
def w972854 (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def v080436 (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def w779333 (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def w623087 (r : ℝ) (P Q : Submodule K (w295602 n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ Q, v080436 v s y ∧ v080436 v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem v660036 {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.w173738 a b).trans (max_le p q)) (by simpa using h0) h
theorem v080436.add {x y : ι → K} (a : v080436 v r x) (b : v080436 v r y) : v080436 v r (x + y) := fun i => (v.w173738 _ _).trans (max_le (a i) (b i))
theorem w779333.add {A B : Matrix ι κ K} (a : w779333 v r A) (b : w779333 v r B) : w779333 v r (A + B) := fun i => v080436.add (a i) (b i)
theorem w779333.v821038 [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : w779333 v r A) (b : v080436 v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    v080436 v (r * s) (A *ᵥ x) := fun i => v660036 _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem w779333.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : w779333 v r A) (b : w779333 v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    w779333 v (r * s) (A * B) := fun i j => a.v821038 (x := fun k => B k j) (fun k => b k j) p q i
theorem w770000 : w779333 v 1 (1 : w427199 n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : w295602 n K) (i : ℤ) : Submodule K (w295602 n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : w295602 n K) (i : ℤ) : Submodule K (w295602 n K) := ⨆ j ≤ i, wt L h j
def w873665 (c : ℕ) (h : w295602 n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def v364617 (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (w825663 L K).det)
def w481399 (K : Type) [Field K] : Set (w427199 n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def v888293 (S : Set (w427199 n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def v817048 (x : w295602 n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | w954675 L g}, w954675.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ v888293 (w481399 L K)
def w943703 (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | w779333 v 1 g ∧ w779333 v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact w779333.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, w770000, fun i j => by simp⟩
def w646443 (h : w295602 n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | w779333 v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, w223984, y2, w501625⟩ := b.2 i x m s p q
    obtain ⟨z, w617143, w020316, w209388⟩ := a.2 i y w223984 s p y2
    refine ⟨z, w617143, w020316, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact v080436.add (one_mul (|r| * s) ▸ a.1.v821038 w501625 one_pos.le (by positivity)) w209388⟩⟩,
  w770000, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def w488775 (b : ℝ) (g : GL (Fin n) K) : Prop := w779333 v b g.1 ∧ w779333 v b g⁻¹.1
variable [CharZero K]
def w213904 (y : w295602 n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def w896646 (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, w213904 L y g}
def w265173 (c : ℕ) (V : Submodule K (w295602 n K)) (h : w295602 n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), v080436 v r y ∧ w213904 L y g
structure w568236 (c : ℕ) (e : w427199 n K) (h x E F : w295602 n K) (B : Prop) : Prop where
  w319400 : e * e = e ∧ eᵀ * w825663 L K = w825663 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  w084346 : w873665 L c h ∧ w873665 L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  w692204 : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def w046856 (P : ℕ → ℕ → ∀ {n : ℕ} (_ : w148367 n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : w148367 n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), v364617 L v c b → P c C L v b
def w681509 : Prop := w046856 fun c C n L K _ _ v b => ∀ h, w873665 L c h → v080436 v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  w779333 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : w295602 n K))
def w643235 : Prop := w046856 fun _ C n L K _ _ v b => w896646 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), w213904 L y g → w954675 L k.1 → w213904 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, w213904 L y g ∧ w213904 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → v080436 v r y → w779333 v (b ^ C * r) (g.1 - 1)
def w981869 : Prop := w046856 fun c C _ L K _ _ v b => ∀ V h r, w873665 L c h → v080436 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), v080436 v r m → ∃ u, w265173 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, w265173 L v c V h r u → u ∈ w896646 L K ∧ w779333 v (b ^ C * r) (u.1 - 1) ∧ w265173 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', w265173 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def w350316 : Prop := w046856 fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (w295602 n K)) (I : Set ℤ), w873665 L c h → v080436 v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    w623087 v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, w265173 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def w920562 : Prop := w046856 fun c C _ L K _ _ v b => ∀ V h h' r s, w873665 L c h → v080436 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → w873665 L c h' → h' ∈ V → v080436 v s (h' - h) → b ^ C * r < 1 →
    (∀ i, w623087 v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', w265173 L v c V h (b ^ C * r) u ∧ w265173 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', w265173 L v c V h r u → w265173 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, w623087 v (b ^ C * r) (lo L h' i) (lo L h i) ∧ w623087 v (b ^ C * r) (lo L h i) (lo L h' i)
def w541723 : Prop := ∀ n (L : w148367 n) (K : Type) [Field K] [CharZero K] c (S : Set (w295602 n K)), (w825663 L K).det ≠ 0 →
  (∀ a ∈ S, w873665 L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def w618805 : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], w488775 (w972854 l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ w943703 L (w972854 l) (l ^ j)⁻¹
def w330313 : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime]
abbrev w872068 (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def w513889 (l : ℕ) [Fact l.Prime] : Subgroup (w872068 n l) := w943703 L (w972854 l) ‖(3 : ℚ_[l])‖
structure w449706 (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : w872068 n l) where
  (e₁ e : w427199 n ℚ_[l])
  (h h' x E F : w295602 n ℚ_[l])
  t₀ : w872068 n l
  ok : v364617 L (w972854 l) c (l ^ β) ∧ 0 < a
  ty : w568236 L c e h x E F B ∧ w873665 L c h'
  w236842 : (∀ y ∈ [h, h', x], v080436 (w972854 l) (l ^ β) y) ∧ w779333 (w972854 l) (l ^ β) e ∧ w779333 (w972854 l) (l ^ β) e₁ ∧ w488775 (w972854 l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ w481399 L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ v888293 {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ v817048 h → k ∈ v888293 {δ.1}) ∧
    (k ∈ v888293 {δ.1} → k ∈ v817048 h ⊓ v817048 h') ∧ (B → k ∈ v888293 {w.1} ⊓ v817048 h → k ∈ v888293 {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : w872068 n l} (d : w449706 L l c a β B δ w t)
def w449706.K' : Subgroup (w872068 n l) := w513889 L l ⊓ w646443 L (w972854 l) d.h' (l ^ a)⁻¹
def w449706.P (C : ℕ) : Subgroup (w872068 n l) := w943703 L (w972854 l) (l ^ (C * β))⁻¹ ⊓ v888293 {d.e, w.1} ⊓ v817048 (d.x - d.e *ᵥ d.x) ⊓
  w646443 L (w972854 l) d.h (l ^ (a + C * β))⁻¹ ⊓ w646443 L (w972854 l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure w856118 (K' P : Subgroup (w872068 n l)) (δ w t : w872068 n l) (e : w427199 n ℚ_[l]) (m I J : ℕ) : Prop where
  w499190 : K' ≤ w513889 L l ∧ P ≤ w513889 L l ∧ w943703 L (w972854 l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ w488775 (w972854 l) (l ^ m) t
  w085426 : ∃ 𝒱 : Finset (w872068 n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ w513889 L l ⊓ v888293 {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ v888293 {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ w896646 L ℚ_[l], z⁻¹ * g * k * t ∈ w513889 L l
  sp : ∃ 𝒮 : Finset (w872068 n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ w896646 L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l → k = k'
end
def w095298 (P : ℕ → ℕ → ∀ {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l},
    w449706 L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : w449706 L l c a β B δ w t), P C C' d
def w024916 : Prop := w095298 fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ w513889 L l ⊓ v888293 {δ.1, w.1}, ∃ u,
  w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def w179579 : Prop := w095298 fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, w856118 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def w700140 : Prop := w095298 fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ w896646 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ v888293 {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def w851379 : Prop := w095298 fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ w513889 L l → w488775 (w972854 l) (l ^ (C' * β)) (t⁻¹ * k * t)
def w296086 : Prop := w095298 fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ v888293 {δ.1, w.1} ⊓ MulAction.stabilizer (w872068 n l) (↑(u * t) : w872068 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (w513889 L l).relIndex S ∧ ∀ s ∈ S, w488775 (w972854 l) (l ^ (C' * β)) (t⁻¹ * s * t)
def w641812 : Prop := w095298 fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, w856118 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def w848034 : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime] (δ w t : w872068 n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ v888293 {δ.1, w.1} →
  w488775 (w972854 l) (l ^ m) t → (l = 3 → 0 < m) → w856118 L (w513889 L l) (w943703 L (w972854 l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def w792789 : Prop := w095298 fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    w488775 (w972854 l) (l ^ (4 * a + C' * β)) g ∧ w779333 (w972854 l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, v080436 (w972854 l) 1 y →
      ∃ y' ∈ lo L d.h' 0, v080436 (w972854 l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → v080436 (w972854 l) 1 ((k * t)⁻¹.1 *ᵥ y) → v080436 (w972854 l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end w581521.w608183
