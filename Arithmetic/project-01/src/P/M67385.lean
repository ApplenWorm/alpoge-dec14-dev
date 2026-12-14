import P.M85070
import P.M86950
import P.M99437
import P.M54094
set_option autoImplicit false

namespace w464343
open MvPolynomial IntermediateField w955610 E291425 Matrix w740347 w456828 w439130.V.w618655 NumberField w858682
open Fintype (card)
open Module (finrank)
noncomputable section
theorem _root_.w858682.w812906.w412024 {M δ : ℕ} {g : w480226 M → w480226 M} {z : w480226 M} (d : 2 ≤ δ) (h : w480226 M → ℝ) (a : ∃ c : ℝ, ∀ n, h (g^[n] z) ≤ δ ^ n + c) :
    ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := w624930.w943200.w059429 d (a.imp fun c a n => by have := a n; push_cast; linarith)
abbrev w222084 : Prop := w858682.w222084
abbrev w025473 : Prop := w858682.w025473
class v139598 where
  K : v896959
  ω : ℝ
  one : 1 ≤ ω
abbrev v641076 [π : v139598] : Type := π.K.F
def w164138 : Prop := ∀ (E₀ κ : Type) [Field E₀] [NumberField E₀] (j : E₀ →+* w687479) (K : v896959) (x : κ → K.F) (g : ℕ) (H : ℝ), finrank ℚ E₀ ≤ g →
  w901613.w360195 E₀ ≤ g → 0 ≤ H → (∀ l, w901613.w168457 ![1, x l] ≤ H) → ∃ E : v896959, (∀ a, j a ∈ E.F) ∧ (∀ l, (x l : w687479) ∈ E.F) ∧
    finrank ℚ E.F ≤ g * finrank ℚ K.F ∧ w901613.w360195 E.F ≤ finrank ℚ E.F * ((T 3 (finrank ℚ K.F) : ℕ) * (H + 1) + g)
def w301542 : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H Δ : ℝ) (N : ℕ), n + card Λ + card B ≤ g → finrank ℚ E ≤ g →
  w901613.w360195 E ≤ finrank ℚ E * Δ → 0 < N → N ≤ g → (∀ l, IsIntegral ℤ (N * mu l) ∧ ∀ v : InfinitePlace E, v (mu l) ≤ N) → (∀ β i, v992012 g (u β i)) → 0 ≤ H →
  (∀ i, w901613.w168457 ![1, y i] ≤ H) → ¬ w536890 (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, w473002 (fun p => Real.log (w225675 p)) j v α β ≤ finrank ℚ E * (H + Δ + (T 30 g : ℕ))
def w611278 : Prop := ∃ e : ℕ → ℕ, (∀ g, e g ≤ T 9 g) ∧ w439130.V.w214750.w291154 e e
def w527224 : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  w963519 ℚ D (w ∘ S) → B.w889322 g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, v992012 g (F a)) → v992012 g q →
  (∀ a, (∀ i, v992012 g (p a i)) ∧ ∀ i, v992012 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, w799124 D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (w874281 · fun k => aeval w (s a k))) →
  ∃ mu : Λ → w687479, (∀ x : κ → w687479, w440010 w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (K : v896959) (x : κ → K.F) (H : ℝ), finrank ℚ K.F ≤ g → 1 ≤ H → w440010 w x → ¬ w536890 (W g) (x ∘ S) → (∀ l, w901613.w168457 ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : w687479)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring K.F, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ : MvPolynomial κ ℤ, w874281 O (fun k => aeval x (s a k)) = O.valuation (aeval x ξ) ^ e) → e * v818239 (fun i => aeval (Sum.elim (fun l => (x l : w687479)) mu) (p a i)) ≤
          w901613.w168457 (fun k => aeval x (s a k)) + e * ((β.card + (T 4 (finrank ℚ K.F) : ℕ)) * H + (W g : ℕ))

def w884680 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : S.w889322 ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → w387038 Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : v393366 Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), w963519 ℚ D y →
    v658437 Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      w799124 D (η * (C.map (algebraMap Ω L) *ᵥ w401430 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (w874281 O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, w874281 O ((v987712 Φ.F)^[ν] (x i)) ^ w a
variable [v139598]
def w812906 {M : ℕ} (g : w480226 M → w480226 M) (δ l : ℕ) (z : w480226 M) : Prop := ∃ c : ℝ, ∀ n, l * v818239 (g^[n] z) ≤ v139598.ω * δ ^ n + c
namespace w812906
variable {M M' δ l l' : ℕ} {g : w480226 M → w480226 M} {g' : w480226 M' → w480226 M'} {z : w480226 M}
theorem v665726 : w812906 g δ 0 z := ⟨0, fun n => by simpa using mul_nonneg (zero_le_one.trans v139598.one) (by positivity)⟩
theorem mono (q : l' ≤ l) : w812906 g δ l z → w812906 g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (w663510 _)).trans (a n)⟩
theorem v480059 (m : ℕ) : w812906 g δ l z → w812906 g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : w812906 g δ (δ * l) z → w812906 g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : w480226 M → w480226 M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → v818239 w ≤ v818239 v + C) {w : w480226 M'}
    (m : Z z w) : w812906 g δ l z → w812906 g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem w059429 (d : 2 ≤ δ) (h : w480226 M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ v818239 v + C) :
    w812906 g δ 1 z → ∃ n, h z ≤ 2 * v139598.ω ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 * v139598.ω := fun ⟨c, a⟩ => by
  have p : 0 < v139598.ω := one_pos.trans_le v139598.one
  refine (w858682.w812906.w412024 (g := g) d (fun v => h v / v139598.ω) ⟨(c + C) / v139598.ω, fun n => ?_⟩).imp fun n t => t.imp (div_le_iff₀ p).1 fun t => ?_
  · have := a n
    rw [add_div' _ _ _ p.ne']
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith [b (g^[n] z)]) p.le
  rwa [← add_div, ← mul_div_assoc, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at t
end w812906
structure w886607 (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (w387038 M w687479)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg w687479 (w387038 M w687479 ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → w387038 M w687479
  w169362 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : w480226 M, I ≤ w001567 w687479 x → v987712 F x = 0 → x = 0
namespace w886607
variable {M κ δ : ℕ} (D : w886607 M κ δ)
def P (l : ℕ) : Set (w480226 M) := {x | x ≠ 0 ∧ D.I ≤ w001567 w687479 x ∧ (∀ j, ∃ q : v641076, x j = q) ∧ w812906 (v987712 D.F) δ l x}
theorem v034485 {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem w146118 {l : ℕ} {x : w480226 M} {c : w687479} (h : c ≠ 0) : w812906 (v987712 D.F) δ l x → w812906 (v987712 D.F) δ l (c • x) :=
  w812906.map (Z := fun v w => ∃ c : w687479, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ v035323.w084188 D.w169362 c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, w148100 _ a, add_zero]) ⟨c, h, rfl⟩
def w932892 (G : ℕ) (H : w387038 M w687479) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def w962158 (G : ℕ) (Y : Set (w480226 M)) : Prop := ∀ H, D.w932892 G H → ∃ x ∈ Y, eval x H ≠ 0
structure v364617 (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : w480226 M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ w001567 w687479 x
  w006465 : ∀ x ∈ D.P 0, ∃ c : w687479, c • v987712 D.F x ∈ D.P 0
  dense : D.w962158 G (D.P G)
  deg : finrank ℚ v641076 ≤ k
theorem v364617.next {D : w886607 M κ δ} {k G l : ℕ} (o : D.v364617 k G) {x : w480226 M} (h : x ∈ D.P (δ * l)) : ∃ c : w687479, c • v987712 D.F x ∈ D.P l :=
  (o.w006465 x (D.v034485 (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.w146118 (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def w892880 : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra w687479 L] (x : Fin (M + 1) → L) (φ : L →ₐ[w687479] L)
  (V : Submodule w687479 L), w001567 w687479 x = D.I → adjoin w687479 (Set.range x) = ⊤ → φ ∘ x = v987712 D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over w687479 O → O.valuation a ≤ w874281 O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span w687479 (Set.range x)
def w135607 (g : Matrix (Fin (M + 1)) (Fin (M + 1)) w687479) (U : ℝ) : Prop := ∀ x ∈ D.P 1, v818239 (g *ᵥ x) ≤ U
def v667774 (D' : w886607 M κ δ) : Prop := ∃ (u : Matrix (Fin (M + 1)) (Fin (M + 1)) w687479) (c : w687479), (∀ i j, ∃ q : v641076, u i j = q) ∧ u.det ≠ 0 ∧ c ≠ 0 ∧
  ∀ x : w480226 M, (D'.I ≤ w001567 w687479 (u *ᵥ x) ↔ D.I ≤ w001567 w687479 x) ∧ (D.I ≤ w001567 w687479 x → v987712 D'.F (u *ᵥ x) = c • u *ᵥ v987712 D.F x)
end w886607
def w159674 (P : ∀ {M κ δ : ℕ}, w886607 M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : w886607 M κ δ) k G, D.v364617 k G → P D k G
def w842685 : Prop := w159674 fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → w387038 M w687479, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def w492923 : Prop := w159674 fun {M κ δ} D k G => ∀ g (U : ℝ), D.w892880 → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.w135607 g U →
  ∃ D' : w886607 M κ δ, D.v667774 D' ∧ D'.v364617 k G ∧ D'.w892880 ∧ D'.w135607 1 ((T 4 k : ℕ) * U)
def w675701 : Prop := w159674 fun D k G => (∃ U, D.w135607 1 U) ∧ ∀ u : ℕ, T 12 (k + u) ≤ G → ¬ D.w135607 1 u

structure w805183 {M κ δ : ℕ} (D : w886607 M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → v641076
  low : ∀ i, w901613.w168457 ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ w536890 G (b ∘ S)
  Ω : Type
  [w397363 : Field Ω]
  [w532367 : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  w002935 : B.w889322 j (β ∘ S) β
  I : Ideal (w387038 M Ω)
  hom : Hom I
  w281695 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (w387038 M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.w676138 (β ∘ f i)) P ∈ I
  w234448 : ∀ i, X i ^ (t + δ) - ∑ l, C.w676138 (β ∘ c i l) * C.w676138 (β ∘ f l) ∈ I
  sp : ∃ a : w687479, a ≠ 0 ∧ ∀ i, C.w676138 (fun μ => (b (f i μ) : w687479)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.w676138 (fun μ => (b (c i l μ) : w687479)) * C.w676138 (fun μ => (b (f l μ) : w687479)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : w387038 κ w687479, rename e P ∈ D.I → P = 0
  Δ : w387038 M w687479
  off : D.w932892 k Δ
  w715738 : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), v658437 I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, w854558 j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → w480226 M, (∀ i, D.I ≤ w001567 w687479 (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      w440010 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : w687479)) z.uncurry)
attribute [instance] w805183.w397363 w805183.w532367
def w937554 : Prop := w159674 fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.w135607 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (w805183 D (T 40 k) j (G₀ j) U)
structure w313887 {M κ δ : ℕ} (D : w886607 M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : v393366 D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) w687479
  det : ∀ a, (C a).det ≠ 0
  w161820 : ∀ l, (Fin l → w480226 M) → Prop
  nil : w161820 0 Fin.elim0
  smul : ∀ l x (c : Fin l → w687479), (∀ i, c i ≠ 0) → w161820 l x → w161820 l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, w161820 l x → ∃ H, D.w932892 G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → w161820 (l + 1) (Fin.snoc x z)
  ht : ∀ x, w161820 m x → ∀ a, v818239 (C a *ᵥ w401430 (A.P a) x) ≤ Θ
def w645496 : Prop := w159674 fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.w135607 1 U →
  w805183 D k' j G₀ U → Nonempty (w313887 D (T 50 j) m (W (W (W m))) ((T 7 k' : ℕ) * U + (W (W m) : ℕ)))
def w230289 {M κ δ : ℕ} (D : w886607 M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : v393366 D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) w687479)
  (Y : Finset (w480226 M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.w962158 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ w001567 w687479 x ∧
    ∀ a, ∀ z ∈ ({x, v987712 D.F x} : Set (w480226 M)), v818239 (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def w954241 : Prop := w159674 fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → w313887 D j m G' Θ →
  w230289 D j ((T 20 j : ℕ) * (Θ / m + 1))
def w793860 : Prop := w159674 fun D k _ => ∀ j (ε : ℝ), k ≤ j → v139598.ω ≤ ε → D.w892880 → w230289 D j ε → ∃ g, g.det ≠ 0 ∧ D.w135607 g ((T 40 j : ℕ) * ε)
def w481345 : Prop := ∀ M κ δ (D : w886607 M κ δ) k, D.v364617 k (W (w499190 k)) → D.w892880 → ∃ D', D.v667774 D' ∧ D'.v364617 k (W (w499190 k)) ∧ D'.w135607 1 ((w499190 k : ℕ) * v139598.ω)
def w582107 : Prop := w492923 → w675701 → w937554 → w645496 → w954241 → w793860 → w481345
def w588512 : Prop := w159674 fun {M _ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.w135607 1 U → ∀ β ≤ k, ∃ (r : ℕ) (g : Y.v974137 v641076 M δ β r) (a : w687479), a ≠ 0 ∧
  g.size ≤ (T 50 k : ℕ) * U ∧ ∀ x : w480226 M, (g.w662836 x ↔ ∀ P ∈ D.I, P.IsHomogeneous β → eval x P = 0) ∧
    (D.I ≤ w001567 w687479 x → g.v089970 x = a • v987712 D.F x)
end
def w424917 : Prop := (∀ [v139598], w481345 ∧ w675701 ∧ w588512) → w795810
def w625045 : Prop := ∀ N δ e, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.v089970^[n] x) G ≠ 0) →
  ∀ H : MvPolynomial (Fin (N + 1)) K, H ≠ 0 → H.IsHomogeneous e → ∃ n ≤ W (N + δ + e), eval (f.v089970^[n] x) H ≠ 0
def w838790 : Prop := w795810 → w625045 → w805659

end w464343
