import P.M75164
import P.M17692

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
open w063846

def w430843 {n : ℕ} (γ : w473129 n) : w427199 n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def v015092 {n : ℕ} (U : w508236 n) : Submodule ℂ (w295602 n ℂ) := Submodule.span ℂ ((fun x => v337716 (w729349 x)) '' (U : Set (w295602 n ℚ)))
def w343542 {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace w063846
variable (D : w063846)
def w481399 (U : w508236 D.n) : w508236 D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def w107538 (U : w508236 D.n) : w508236 D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : w508236 D.n) (y : w295602 D.n ℝ) : Submodule ℂ (w295602 D.n ℂ) := v015092 U ⊓ LinearMap.range (D.pm y).mulVecLin
def v547096 (U : w508236 D.n) (N : ℕ) (v : w427199 D.n ℤ) : Prop := 0 < N ∧ ∀ a, w684624 (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • w684624 a - w684624 (v *ᵥ a)) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0
def w296332 (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ D.w107538 (D.v804134 y) = ⊥
def w537560 (S K : Set (w295602 D.n ℝ)) : Set (Set (w295602 D.n ℝ)) :=
  {Y | (∃ γ, w323984 D.L D.y₀ γ ∧ Y = v089970 γ '' S) ∧ (Y ∩ K).Nonempty}
def v893965 (S : Set (w295602 D.n ℝ)) (x : w295602 D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.w499190 3, v089970 γ x ∈ S → v089970 γ '' S = S
def w346320 (B : Set (w295602 D.n ℝ)) : Prop :=
  ∀ f f', D.w750543 f → D.w750543 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def v858877 (B : Set (w295602 D.n ℝ)) (U : w508236 D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → w473129 D.n),
  (∀ i, γ i ∈ D.w499190 3 ∧ ∀ y ∈ B, v089970 (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (w430843 (γ i) - 1)
variable {D} (C : D.v410370)
def v410370.w202300 (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (N : ℕ) (x x' : w295602 D.n ℝ) : Prop := ∃ v, C.w180751 σ x x' v ∧ w217210 N (v N) (u N)
def v410370.w730679 (σ : ℂ ≃+* ℂ) (u : ℕ → w427199 D.n ℤ) (B S : Set (w295602 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.w202300 σ u N x x'
end w063846
namespace F
def w249175 : Prop := ∀ (D : w063846) (M : ℕ), (∀ γ, γ ∈ D.w499190 M ↔ w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1) ∧
  ∀ γ, w323984 D.L D.y₀ γ → D.v463352 D (w430843 γ)
def w311857 : Prop := ∀ (D : w063846) U y, D.w496948 U y → (∃ N, D.v699124 U N) ∧ (∀ N, D.v699124 U N ↔ ∃ v, D.v547096 U N v) ∧
  (∃ a ∈ w398963 U, y - a ∈ w398963 (D.w481399 U)) ∧ D.w496948 (D.w481399 U) y ∧ D.w668408 (D.v804134 y) y ∧
  (∀ x ∈ D.X, x ∈ D.v460018 U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.w457948 U y ∧ D.w346320 (D.v460018 U y) ∧
  ∀ N v, D.v547096 U N v → ∀ x ∈ D.X, D.w746031 (v.map (Int.cast : ℤ → ℂ)) x ↔ D.w496948 U x
def w973823 : Prop := ∀ (D : w063846) U y, D.w496948 U y → (∀ x ∈ D.v460018 U y, D.w496948 U x ∧ D.w457948 U x = D.w457948 U y) ∧
  (∀ U', D.w496948 U' y → D.v460018 U y ⊆ D.v460018 U' y → D.w457948 U y ≤ D.w457948 U' y ∧ (D.w457948 U' y ≤ D.w457948 U y → D.v460018 U y = D.v460018 U' y)) ∧
  ∀ (O : Set (w295602 D.n ℝ)) (𝒳 : Set (Set (w295602 D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.w496948 U' y' ∧ S = D.v460018 U' y') → O ∩ D.v460018 U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.v460018 U y ⊆ S
def w814132 : Prop := ∀ (D : w063846) U y, (D.w496948 U y → ∃ U₀ ≤ U, D.v970510 U₀ y ∧ D.v460018 U₀ y = D.v460018 U y) ∧
  (D.v970510 U y → (∀ x ∈ D.v460018 U y, D.v970510 U x) ∧ D.w107538 U = U ∧
    ∀ U' y', D.w496948 U' y' → D.v460018 U y ⊆ D.v460018 U' y' → U ≤ U')
def w753698 : Prop := ∀ (D : w063846) U y, (D.w668408 U y → (∀ x, x ∈ D.v460018 U y → D.w668408 U x) ∧ D.sd y ≤ D.w457948 U y ∧
    ∀ x, D.w496948 U x → D.w457948 U x = D.w457948 U y → x ∈ D.v460018 U y) ∧
  (D.w496948 U y → D.w668408 (U ⊔ D.v804134 y) y ∧
    D.w457948 (U ⊔ D.v804134 y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.v804134 y) y) = D.sd y + D.w457948 U y)
def w997614 : Prop := ∀ (D D' : w063846) α U y, D.v463352 D' α → D.w496948 U y → D'.w496948 (U.map α.mulVecLin) (w343542 α *ᵥ y) ∧
  (w343542 α).mulVec '' D.v460018 U y = D'.v460018 (U.map α.mulVecLin) (w343542 α *ᵥ y) ∧
  D'.w457948 (U.map α.mulVecLin) (w343542 α *ᵥ y) = D.w457948 U y ∧ D'.v804134 (w343542 α *ᵥ y) = (D.v804134 y).map α.mulVecLin ∧
  (D.v970510 U y → D'.v970510 (U.map α.mulVecLin) (w343542 α *ᵥ y))
def w406020 : Prop := ∀ D : w063846, {y | D.w296332 y}.Countable ∧ (∀ y ∈ D.X, D.w296332 y ↔ D.sd y = 0) ∧
  ∀ U y, D.w668408 U y → y ∈ closure {x ∈ D.v460018 U y | D.w296332 x}
def w298796 : Prop := ∀ (D : w063846) P (c : ℝ) N, 0 < c → {U | D.v699124 U N ∧ ∃ y, D.v035323 P c y ∧ D.w496948 U y}.Finite
def w194522 : Prop := ∀ (D : w063846) P (c : ℝ) U y, 0 < c → D.w496948 U y → (D.w537560 (D.v460018 U y) {x | D.v035323 P c x}).Finite
def w410663 : Prop := ∀ (D : w063846) U y, D.w496948 U y → (∀ K ⊆ D.X, IsCompact K → (D.w537560 (D.v460018 U y) K).Finite) ∧
  ∀ M U' y', D.w496948 U' y' → D.v460018 U' y' ⊆ w059429 (D.w499190 M) (D.v460018 U y) → ∃ γ ∈ D.w499190 M, D.v460018 U' y' ⊆ v089970 γ '' D.v460018 U y
def w078834 : Prop := ∀ (D : w063846) U y (O : Set (w295602 D.n ℝ)), D.w496948 U y → IsOpen O → (O ∩ D.v460018 U y).Nonempty →
  ∃ x ∈ O, D.v893965 (D.v460018 U y) x
def v458626 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u, C.w180751 σ y y' u → ∀ γ ∈ D.w499190 3, ∀ y'' u'',
  C.w180751 σ (v089970 γ y) y'' u'' → ∃ β ∈ D.w499190 3, y'' = v089970 β y' ∧ ∀ N, 0 < N → w217210 N (u'' N * γ.1) (β.1 * u N)
def v739701 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u M, C.w180751 σ y y' u → 0 < M → 3 ∣ M →
  w810138.F.w003027 D.X (w810138.F.w357546 (C.θ M)) (C.w202300 σ u M)
def w171972 : Prop := ∀ (D : w063846) U y, ∀ β ∈ D.w499190 3, D.v970510 U y → v089970 β '' D.v460018 U y = D.v460018 U y →
  U.map (w430843 β).mulVecLin = U ∧ ∀ z ∈ D.w481399 U, w430843 β *ᵥ z = z
def w534748 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u U U', C.w180751 σ y y' u → v743419 u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ w070701, v743419 u U w070701 → v743419 u U (U' ⊓ w070701)) ∧
  v743419 u (D.w107538 U) (D.w107538 U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → v743419 u (D.w481399 U) (D.w481399 U'))
def w790561 : Prop := ∀ (D : w063846) (C : D.v410370) σ x' x u U y B, C.w180751 σ x' x u → D.w496948 U y → x' ∈ B → B ⊆ D.X → D.w346320 B →
  (∀ b ∈ B, ∃ z ∈ w059429 (D.w499190 3) (D.v460018 U y), C.w202300 σ u 3 b z) →
    ∃ γ ∈ D.w499190 3, x ∈ v089970 γ '' D.v460018 U y ∧ C.w730679 σ u B (v089970 γ '' D.v460018 U y)
def w998768 : Prop := ∀ (D : w063846) (C : D.v410370) σ x' x u U U' B, C.w180751 σ x' x u → D.v970510 U x → D.v893965 (D.v460018 U x) x →
  x' ∈ B → C.w730679 σ u B (D.v460018 U x) → D.v970510 U' x' → D.v858877 B U' → v743419 u U' U
def w825489 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u U, C.w180751 σ y y' u → D.v970510 U y → ∃ U', D.v970510 U' y' ∧
  v743419 u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.w457948 U' y' = D.w457948 U y ∧ C.w730679 σ u (D.v460018 U y) (D.v460018 U' y')
def w647537 : Prop := ∀ (D D' : w063846), ∃ (E : w063846) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.v410370) (C' : D'.v410370), ∃ P : E.v410370,
    ∀ σ x y u x' y' u', C.w180751 σ x y u → C'.w180751 σ x' y' u' → P.w180751 σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def w678707 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370) σ α y y' y'' u u'', D.v463352 D' α → C.w180751 σ y y' u →
  C'.w180751 σ (w343542 α *ᵥ y) y'' u'' → ∃ β, D.v463352 D' β ∧ w502244 u u'' α β ∧ y'' = w343542 β *ᵥ y'
def w538196 : Prop := ∀ (D : w063846) y, D.w296332 y → ∃ α, D.v463352 D α ∧ w343542 α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.w481399 (D.v804134 y)) ∧ ∃ P : Polynomial ℂ, D.w046811 y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def w856818 : Prop := ∀ (D : w063846) (C : D.v410370) σ α β y y' u, D.v463352 D α → D.v463352 D β → w343542 α *ᵥ y = y → w343542 β *ᵥ y' = y' →
  C.w180751 σ y y' u → w502244 u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.v132842 y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.v132842 y').charpoly
def w600746 : Prop := ∀ (D : w063846) (C : D.v410370) σ y y' u, C.w180751 σ y y' u → D.w296332 y → D.w296332 y' ∧ v743419 u (D.v804134 y) (D.v804134 y')
def w820545 : Prop := ∀ g, ∃ (D : w063846) (C : D.v410370) (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) (π : w810138.w300491 g → w295602 D.n ℝ),
  (∀ A, w810138.w238469 A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = w684624 b) ↔ ∃ B, ρ a = w810138.v886128 B) ∧
  (∀ τ ∈ w810138.w499241 g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, w810138.w180751 σ τ τ' v → w810138.w217070 3 (v 3) 1 →
    ∃ u, C.w180751 σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, w810138.v886128 A = ρ (w684624 a) → w810138.v886128 B = ρ (w684624 (u N *ᵥ a)) →
      w810138.w217070 N (v N * A) (B * v N)
def w321718 : Prop := w911354 fun D M _ _ θ => M = 3 → (∀ S, D.w060384 S ↔ ∃ U y, D.w668408 U y ∧ S = w059429 (D.w499190 3) (D.v460018 U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.w060384 S ∧ p ∈ S} (D.w245002 p) ∧ w810138.F.dim D.X (w810138.F.w357546 θ) (D.w245002 p) = D.sd p ∧
    ∀ N, D.w146679 (D.w245002 p) N ↔ ∃ U, D.w668408 U p ∧ D.w457948 U p = D.sd p ∧ D.v699124 U N
def v999912 : Prop := ∀ (D : w063846) U U' N v (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ), D.w676963 y → w810138.w750543 (w536605 w) → w890648 1 (w536605 w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.v547096 U N v → D.w668408 U (y 0) → D.w496948 U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.v460018 U' (y 0) ∧ D.w746031 (w t) (y t)) →
    w890648 (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def w074002 : Prop := w911354 fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ),
  w810138.F.v556251 D.X (w810138.F.w357546 θ) V → D.w676963 y → w810138.w750543 (w536605 w) → w890648 1 (w536605 w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.v547096 U N v → D.w668408 U (y 0) → D.w457948 U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.w746031 (w t) (y t)) → w810138.F.v383889 D.X θ D.w245002 V (y 0)
end F

end w581521
