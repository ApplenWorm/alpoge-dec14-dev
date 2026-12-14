import P.M31213
import P.M07519

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Sub (r : ℕ) := Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)
def v918804 (T : w300491 (g + r)) : w300491 g := T.submatrix (Fin.castAdd r) (Fin.castAdd r)
def w769232 {R : Type} (A : v460876 (g + r) R) : v460876 g R :=
  A.submatrix (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r))
def w676138 (T : w300491 (g + r)) : v460876 (g + r) ℂ := fromCols (w073643 T) (Matrix.of fun a =>
  Fin.addCases (fun i => star (w073643 T a (Fin.castAdd r i))) fun j => low ℂ g j a)
def w779923 (T : w300491 (g + r)) : v460876 (g + r) ℂ := w676138 T * fromBlocks (I • 1) 0 0 (-I • 1) * (w676138 T)⁻¹
def toC {G : ℕ} (A : v460876 G ℚ) : v460876 G ℂ := A.map (Rat.cast : ℚ → ℂ)
def v015092 {G : ℕ} (𝔩 : Lie G) : Submodule ℂ (v460876 G ℂ) := Submodule.span ℂ (toC '' (𝔩 : Set (v460876 G ℚ)))
def w155687 (A : v460876 (g + r) ℚ) : Prop := w238469 A ∧ ∃ c : ℚ, ∀ j, A *ᵥ low ℚ g j = c • low ℚ g j
def w496948 (𝔩 : Lie (g + r)) (T : w300491 (g + r)) : Prop :=
  T ∈ w982834 g r ∧ (∀ A ∈ 𝔩, w155687 A) ∧ ∀ A ∈ 𝔩, w779923 T * toC A - toC A * w779923 T ∈ v015092 𝔩
def w668408 (𝔥 : Lie (g + r)) (T : w300491 (g + r)) : Prop := T ∈ w982834 g r ∧ (∀ A ∈ 𝔥, w155687 A) ∧ w779923 T ∈ v015092 𝔥
def v460018 (𝔩 : Lie (g + r)) (T₀ : w300491 (g + r)) : Set (w300491 (g + r)) := {T ∈ w982834 g r | w779923 T - w779923 T₀ ∈ v015092 𝔩}
def w457948 {G : ℕ} (𝔩 : Lie G) (T : w300491 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => w805591 T * toC A * w073643 T) '' (𝔩 : Set (v460876 G ℚ))))
def v804134 (T : w300491 (g + r)) : Lie (g + r) := sInf {𝔥 | w779923 T ∈ v015092 𝔥}
def v482476 (g : ℕ) (𝔲 : Sub r) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _
  {A | ∃ S ∈ 𝔲, A = fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0}
def w240665 (𝔲 : Sub r) (T : w300491 (g + r)) : Lie (g + r) := v804134 T ⊔ v482476 g 𝔲
def v537254 (𝔥 : Lie (g + r)) : Set (v460876 (g + r) ℚ) :=
  {A ∈ 𝔥 | w769232 A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = w769232 (A * B - B * A)}}
def w117227 (𝔥 : Lie (g + r)) (N : ℕ) : Prop := ∃ γ : w467740 (g + r), w419489 γ ∧ 𝔥.toSubmodule ≤ Submodule.span ℚ
  {A ∈ 𝔥 | ∃ B : v460876 (g + r) ℤ, (∀ i j, |B i j| ≤ N) ∧ v886128 B = v886128 γ.1 * A * v886128 γ⁻¹.1}

def v956908 (T : w300491 (g + r)) (y : w613553 (g + r) → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin (g + r) → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin (g + r) → ℂ := fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + a j
    let b : Fin (g + r) → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
abbrev w247873 (g r M : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2} × w529675 g M
def co (M : ℕ) (T : w300491 (g + r)) (k : w247873 g r M) : ℂ := v956908 T (Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j =>
    k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0))
def w457624 (g r M : ℕ) : Subgroup (w467740 (g + r)) :=
  Subgroup.closure {γ | w419489 γ ∧ ∀ T ∈ w982834 g r, w478944 (co M T) (co M (v089970 γ.1 T))}
def v454453 {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : ℂ := (α i).prod fun k e => x k ^ e
def v821038 (o : Option {p : Fin r × Fin r // p.1 ≤ p.2}) (j : Fin r) : ℚ :=
  o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def w843587 {M : ℕ} (𝔲 : Sub r) (β β' : w247873 g r M →₀ ℕ) : Prop := β.degree = β'.degree ∧ ∀ S ∈ 𝔲,
  (β.sum fun k e => (e : ℚ) * (v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1)) = β'.sum fun k e => (e : ℚ) * (v821038 k.1 ⬝ᵥ S *ᵥ v821038 k.1)
structure v974137 (g r M : ℕ) (𝔲 : Sub r) where
  n : ℕ
  α : Fin n → w247873 g r M →₀ ℕ
  𝒯 : Finset (Finset (Fin n))
  symm : ∀ S ∈ 𝔲, S.IsSymm
  model : F.v827334 (w982834 g r) (fun T => v454453 α (co M T)) 𝒯
  sep : ∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r,
    w478944 (v454453 α (co M T)) (v454453 α (co M T')) ↔ T' ∈ w059429 (w457624 g r M) (v460018 (v482476 g 𝔲) T)
  perm : ∀ π : w529675 g M ≃ w529675 g M, ∀ i, ∃ i', α i' = (α i).mapDomain (Prod.map id π)
  hom : ∀ i i', w843587 𝔲 (α i) (α i')
  gen : ∀ T ∈ w982834 g r, ∀ s : Finset (w247873 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, w843587 𝔲 β β') →
    ∃ (γ : w247873 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
      ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l)
namespace v974137
variable {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲)
def θ (T : w300491 (g + r)) : Fin D.n → ℂ := v454453 D.α (co M T)
abbrev w357546 := F.w357546 D.θ
def w060384 (_ : v974137 g r M 𝔲) (S : Set (w300491 (g + r))) : Prop :=
  ∃ 𝔥 T, w668408 𝔥 T ∧ v482476 g 𝔲 ≤ 𝔥 ∧ S = w059429 (w457624 g r M) (v460018 𝔥 T)
def v657442 (_ : v974137 g r M 𝔲) (T : w300491 (g + r)) : Set (w300491 (g + r)) := w059429 (w457624 g r M) (v460018 (w240665 𝔲 T) T)
def w632472 (_ : v974137 g r M 𝔲) (S : Set (w300491 (g + r))) (N : ℕ) : Prop :=
  ∃ 𝔥 T, w668408 𝔥 T ∧ w117227 𝔥 N ∧ S = w059429 (w457624 g r M) (v460018 𝔥 T)
def v807956 (K : Subfield ℂ) (T : w300491 (g + r)) := F.v807956 (w982834 g r) D.θ K T
def w627172 (T : w300491 (g + r)) : ℕ := F.dim (w982834 g r) D.w357546 (D.v807956 F.w340002 T)
def w342001 (W : Set (w300491 (g + r))) : ℤ := F.w316019 (w982834 g r) D.w357546 D.w060384 W
def v383889 (V : Set (w300491 (g + r))) (T : w300491 (g + r)) : Prop := F.v383889 (w982834 g r) D.θ D.v657442 V T
def w977758 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → w300491 (g + r)) (q : w300491 (g + r)) : Prop :=
  q ∈ w982834 g r ∧ ∀ f ∈ F.w704162 D.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
end v974137
structure w219914 (σ : ℂ ≃+* ℂ) (T T' : w300491 (g + r)) (u : ℕ → v460876 (g + r) ℤ) : Prop where
  src : T ∈ w982834 g r
  tgt : T' ∈ w982834 g r
  pure : w180751 σ (v918804 T) (v918804 T') fun N => w769232 (u N)
  w555095 : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N')
  row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    w217070 N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : w613553 (g + r) → ℤ,
    σ (v956908 T fun i => (y i : ℚ) / N) = κ * v956908 T' fun i => ((u N' *ᵥ y) i : ℚ) / N
structure v811615 (𝔮 𝔟 w271382 : Lie (g + r)) (𝔲 : Sub r) : Prop where
  le : 𝔟 ≤ 𝔮 ∧ 𝔮 ≤ 𝔟.normalizer ∧ w271382 ≤ 𝔮 ∧ v482476 g 𝔲 ≤ w271382 ⊓ 𝔟
  ex : ∀ T, w668408 𝔮 T → ∃ T' ∈ v460018 𝔟 T, w668408 w271382 T' ∧ w457948 (w271382 ⊓ 𝔟) T' = Module.finrank ℚ 𝔲
def w573246 (g₁ r₁ g r : ℕ) : Fin (g₁ + r₁) ⊕ Fin (g + r) ≃ Fin ((g₁ + g) + (r₁ + r)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)
def w228578 {g₁ r₁ : ℕ} (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) : w300491 ((g₁ + g) + (r₁ + r)) :=
  reindex (w573246 g₁ r₁ g r) (w573246 g₁ r₁ g r) (fromBlocks s 0 0 T)
def w481202 (T : ℂ → w300491 (g + r)) : Prop := w750543 (w536605 T) ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ w982834 g r
def w169089 (g r M : ℕ) (𝔲 : Sub r) (V : Set (w300491 (g + r))) : Prop := ∃ j₀ : Fin r,
  𝔲 = Submodule.span ℚ {single j₀ j₀ 1} ∧
    V ⊆ w059429 (w457624 g r M) {T ∈ w982834 g r | ∀ j ≠ j₀, ∀ a ≠ Fin.natAdd g j, T a (Fin.natAdd g j) = 0}
abbrev w263970 := ∀ g r _M : ℕ, Sub r → Set (w300491 (g + r)) → Prop
def v783589 : w263970 := fun _ _ _ _ _ => True
def w820043 (P : ∀ (g r M : ℕ) (𝔲 : Sub r), v974137 g r M 𝔲 → Prop) : Prop :=
  ∀ g, w143928 fun M => ∀ r 𝔲 D, P g r M 𝔲 D

def w559053 : Prop := ∀ g, w143928 fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (v974137 g r M 𝔲)
def w378522 : Prop := ∀ g r σ (T : w300491 (g + r)) τ' u₀, T ∈ w982834 g r → w180751 σ (v918804 T) τ' u₀ → ∀ L, 0 < L →
  ∃ T' u, w219914 σ T T' u ∧ v918804 T' = τ' ∧ (∀ N, w769232 (u N) = u₀ N) ∧
    ∀ j, u L *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1
def w183430 : Prop := ∀ g r σ (T T' : w300491 (g + r)) u (𝔲 : Sub r), w219914 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
  w457948 (w240665 𝔲 T') T' = w457948 (w240665 𝔲 T) T ∧ v743419 u (v537254 (w240665 𝔲 T)) (v537254 (w240665 𝔲 T'))
def w289549 : Prop := w820043 fun g r M 𝔲 D => F.Spec (w982834 g r) D.θ D.w060384 D.v657442 D.w632472 (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, w668408 𝔥 T → v482476 g 𝔲 ≤ 𝔥 →
    F.dim (w982834 g r) D.w357546 (w059429 (w457624 g r M) (v460018 𝔥 T)) + Module.finrank ℚ 𝔲 = w457948 𝔥 T
def w627678 : Prop := ∀ g, w143928 fun M => ∀ r (T : ℂ → w300491 (g + r)) (c₀ : w247873 g r M), w481202 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, w496948 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) ∧
    ∀ a b, w890648 a (w536605 T) → w890648 b (fun t => F.v343061 (co M) c₀ (T t)) → w457948 𝔩 (T 0) + 1 ≤ a + b
def w584686 : Prop := w820043 fun g r _ 𝔲 D => ∀ V (T : ℂ → w300491 (g + r)), F.v556251 (w982834 g r) D.w357546 V → w481202 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → w890648 1 (w536605 T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ v460018 (v482476 g 𝔲) (T 0)) → D.v383889 V (T 0)
def w090886 : Prop := ∀ g, w143928 fun M => ∀ r (W : Set (w300491 (g + r))), F.w989219 (w982834 g r) (F.w357546 (co M)) W →
  ∃ (B : Set (w300491 (g + r))) (h : w300491 (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.w357546 (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ w059429 (w457624 g r M) B) ∧
    (∀ T ∈ B, w496948 𝔩 T ∧ B ⊆ v460018 𝔩 T ∧ ∀ w431854, B ⊆ v460018 w431854 T → 𝔩 ≤ w431854) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → w467740 (g + r)),
      (∀ i, γ i ∈ w457624 g r M ∧ ∀ T ∈ B, v089970 (γ i).1 T ∈ B) ∧ ∀ Y, w155687 Y →
        A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y)
def w179945 : Prop := w820043 fun g r _ _ D => ∀ (g₁ r₁ : ℕ) V (ε : ℝ), F.v556251 (w982834 g r) D.w357546 V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ w982834 g₁ r₁, ∀ (k N : ℕ) (S : Finset (w300491 (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (w982834 g r) D.w357546 (D.v657442 p) = k ∧ ∃ 𝔥, w668408 𝔥 (w228578 s p) ∧ w117227 𝔥 N ∧
      ∀ T ∈ w982834 g r, w668408 𝔥 (w228578 s T) → T ∈ D.v657442 p) →
    (∀ p ∈ S, ∀ q ∈ S, w478944 (D.θ p) (D.θ q) → p = q) → C * (N : ℝ) ^ ε < S.card → ∃ p ∈ S, D.v383889 V p

def SL : Prop := ∀ g r (𝔮 𝔟 : Lie (g + r)) (𝔲 : Sub r) T, w668408 𝔮 T → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → v482476 g 𝔲 ≤ 𝔟 →
  ∃ w271382 w200115, 𝔲 ≤ w200115 ∧ v811615 𝔮 𝔟 w271382 w200115 ∧ ((∀ A ∈ 𝔮, ∀ B ∈ 𝔮, IsNilpotent A → IsNilpotent B → w769232 A = 0 →
    w769232 B = 0 → A * B - B * A ∈ v482476 g 𝔲) → w200115 = 𝔲)
def w166946 : Prop := w820043 fun g r M 𝔲 D => ∀ (𝔮 : Lie (g + r)) (𝒰 : Ultrafilter ℕ) (p : ℕ → w300491 (g + r)) (z : ℕ),
  v482476 g 𝔲 ≤ 𝔮 → 0 < z → (∀ m, w668408 𝔮 (p m) ∧ D.w627172 (p m) = z) → ∃ 𝔟 q, v482476 g 𝔲 ≤ 𝔟 ∧ 𝔟 ≤ 𝔮 ∧
    w668408 (𝔮 ⊓ 𝔟.normalizer) q ∧ D.w977758 F.w340002 𝒰 p q ∧ Module.finrank ℚ 𝔲 < w457948 𝔟 q ∧
    ∀ w271382 w200115 (D₁ : v974137 g r M w200115), v811615 (𝔮 ⊓ 𝔟.normalizer) 𝔟 w271382 w200115 → ∃ (a a' : ℕ → w300491 (g + r)), ∃ q' ∈ v460018 𝔟 q,
      w668408 w271382 q' ∧ D₁.w977758 F.w340002 𝒰 a' q' ∧ ∀ᶠ m in (𝒰 : Filter ℕ), D.v807956 F.w340002 (a m) = D.v807956 F.w340002 (p m) ∧
        a' m ∈ v460018 𝔟 (a m) ∧ w496948 𝔟 (a m) ∧ w668408 w271382 (a' m) ∧ D₁.w627172 (a' m) = 0 ∧
        w457948 𝔟 q + D₁.w627172 q' + z ≤ w457948 (𝔟 ⊓ w240665 𝔲 (a m)) (a m) + D.w627172 q
def w811879 (cls : w263970) : Prop := w820043 fun g r M 𝔲 D => ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → w300491 (g + r)) q,
  (∀ m, p m ∈ w982834 g r) → D.w977758 F.w340002 𝒰 p q → cls g r M 𝔲 (D.v807956 F.w340002 q) →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.w342001 (D.v807956 F.w340002 q) ≤ D.w342001 (D.v807956 F.w340002 (p m))
def w668875 (cls : w263970) : Prop := w820043 fun g r M 𝔲 D => ∀ V, F.w989219 (w982834 g r) D.w357546 V → cls g r M 𝔲 V →
  {W | F.w061664 (w982834 g r) D.w357546 D.w060384 V W}.Finite

def w506229 (cls : w263970) : Prop := w820043 fun g r M 𝔲 D => ∀ (E : Subfield ℂ) V, FiniteDimensional ℚ E →
  ex (1 / (2 * M ^ 2)) ∈ E → F.v556251 (w982834 g r) (F.w704162 D.θ E) V → cls g r M 𝔲 V → ∃ c k : ℕ,
    ∀ d, ∀ p ∈ V, F.w047238 E d (D.θ p) → ¬ D.v383889 V p → D.w632472 (D.v657442 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : w300491 (g + r)) (𝔫 : Lie (g + r)), (∀ y ∈ E, σ y = y) ∧ F.v089376 (w982834 g r) D.θ σ p p' ∧
        w496948 𝔫 p' ∧ v482476 g 𝔲 ≤ 𝔫 ∧ v460018 𝔫 p' ⊆ v460018 (w240665 𝔲 p') p' ∧ Module.finrank ℚ 𝔲 < w457948 𝔫 p' ∧ w117227 𝔫 c
def w662694 : Prop := (w506229 w169089 → w191911) ∧ (w506229 v783589 → w631412 ∧ w191911)

theorem w185112 {A : Type} : @w228282.v556251 A = @F.v556251 A := rfl
theorem w957091 {A : Type} : @w228282.w485932 A = @F.w485932 A := rfl
theorem w932452 {A : Type} : @w228282.w912452 A = @F.w912452 A := rfl
end w228282
