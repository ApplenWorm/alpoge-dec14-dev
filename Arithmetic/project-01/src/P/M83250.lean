import P.M19365
import P.M42459
import P.M55780
import P.M15994
import P.M40813
set_option autoImplicit false

noncomputable section
namespace w249175
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module Additive NumberField
open w439130.w611278 (w864268 w219925)
open w439130.w611278.w864268 (w331436)
def w390492 : Prop := w335149 fun {h _} _ x _ _ => v468098 (w595962.w100696 h 4) x
def w210925 : Prop := w535948 fun _ W ε θ => ∀ R H, 0 < R → Even R → w632181 (w972854 4 ε θ) H → w439130.w611278.Dual.w202907 W R (2 * H)
variable {K : w186652} {A : w864268 K} {m : ℕ}
abbrev w691979 (A : w864268 K) : w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev w207321 (A : w864268 K) : Type := v790910.w207321 (w691979 A)
abbrev w707904 (A : w864268 K) : Type := A.toOver ⟶ A.toOver
abbrev w779333 (g h : ℕ) : Type := w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)
abbrev w098129 (h : ℕ) : Type := V (Fin h) ⧸ w433119 h
def up (A : w864268 K) : v542217 A →+ w207321 A := v790910.w300491.map (w691979 A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def w670872 {k : w036667} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : v419327 K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def w963519 (c : v106995 A m) (y : w207321 A → Fin m → Q) : Prop := ∀ P : w207321 A, ∃ j, v251885 (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => w331436 P.v207258 _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : w207321 A) : w207321 A := ofMul (P.hom ≫ f)
def w265480 {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ w632472 (w691979 A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × w207321 A)) : Prop := (∀ a, w443008 Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (w443008 Ω a, P) ∈ u ↔ j a = v790910.w300491.map (w691979 A) e rfl P
structure v200799 (c : v106995 A m) (e : Q →+* ℂ) (y : w207321 A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ w632472 (w691979 A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × w207321 A)) : Prop where
  w074208 : w963519 c y
  tr : w062698 (w691979 A) Ω j
  w779923 : w265480 Ω j Λ u
  base : Base Λ u
  w456816 : ∃ H ϑ, w292459 Λ H ϑ ∧ (∀ a b, (v229546 H (w443008 Ω a) (w443008 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def v973332 (P : ∀ {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ}, v106995 A m → Prop) : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (m : ℕ) (c : v106995 A m), P c
def w974965 : Prop := v973332 fun {K _ A _} c => (∃ y, w963519 c y) ∧ Function.Injective (up A) ∧ ∀ y, w963519 c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', w478944 (y P) (y P') → P = P') ∧ (∀ (s : v419327 K) P, w478944 (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.v319926 P) ∧
  ∀ S : Set (v542217 A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, v251885 P O) → ∀ P, P ∈ v510590 y (up A '' S)
def w255795 : Prop := v973332 fun c => ∀ e, ∃ y Ω j Λ u, v200799 c e y Ω j Λ u
structure w329807 (c : v106995 A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : w870640) (X : Ab M e ε (Fin A.dim)) (y : w207321 A → Fin m → Q) (j : V (Fin A.dim) →+ w632472 (w691979 A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × w207321 A)) (π : w811617 (Fin A.dim) →+ w207321 A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → w811617 (Fin (8 * A.dim)) →ₗ[ℚ] w811617 (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : w811617 (Fin (8 * A.dim)) → Q)
  w086941 : NumberField M
  emb : v200799 c e y X.Ω j Λ u
  w464246 : ∀ a, v790910.w300491.map (w691979 A) e rfl (π a) = j (v382633 a)
  un : w265173 X π W φ l
  w381272 : w439130.w611278.Dual.w801044 π.ker φ
  w457948 : w558391 e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ w731930 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : w207321 A), 8 • P = 0 → w670872 le s • P = P
  law : v080436 k ε θ fun s N U => ∀ a, N • a ∈ w829584 _ → ∀ i, w670872 le s • π (φ i a) = π (φ i (U a))
def w355281 : Prop := v973332 fun c => Nonempty (w329807 c)
def w159674 (P : ∀ {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ} {c : v106995 A m}, w329807 c → Prop) : Prop :=
  v973332 fun c => ∀ s : w329807 c, P s
variable {c : v106995 A m}
def w329807.Hom (s : w329807 c) : Set (w811617 (Fin A.dim) →ₗ[ℚ] w811617 (Fin (8 * A.dim))) := {ψ | w270328 s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ w829584 _}
def w878822 : Prop := w159674 fun {_ _ A _ _} s => ∃ ψ : Fin 8 → w779333 A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ w179820 s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ w829584 _ → s.π a = 0) ∧ (∀ C y, w179820 s.W s.W C y → w179820 s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : w707904 A) i, IsMonHom f → ∃ (a : w779333 A.dim A.dim) (y : w779333 (8 * A.dim) (8 * A.dim)), w270328 s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ w270328 s.W s.W y ∧
    (∀ b ∈ w829584 _, y b ∈ w829584 _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def w854589 : Prop := w159674 fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', w670872 s.le γ • s.π a = s.π a' →
  w478944 (w972854 4 s.ε s.θ (ψ a')) (γ ∘ w972854 4 s.ε s.θ (ψ a))
def w497402 (P : ∀ {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ} {c : v106995 A m} (_ : w329807 c) {T : Type}
    [AddCommGroup T], (T → w529675 (Fin (8 * A.dim)) 4 → Q) → (w811617 (Fin (8 * A.dim)) →+ T) → (T →+ w098129 (8 * A.dim)) → Prop) : Prop :=
  w159674 fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, w703009 (T := T) s.e s.W x τ ρ → P s x τ ρ
def v658437 (s : w329807 c) {T : Type} [AddCommGroup T] (ρ : T →+ w098129 (8 * A.dim)) (ψ : w779333 A.dim (8 * A.dim)) (f : w207321 A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, w443008 s.W (v382633 (ψ a)) = N *ᵥ w443008 s.X.Ω (v382633 a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → w443008 s.W b = N *ᵥ z → ρ (f P) = b
def w226838 : Prop := w497402 fun {_ _ A _ _} s T _ x τ ρ => ∃ F : w779333 A.dim (8 * A.dim) → w207321 A →+ T, (∀ ψ ∈ s.Hom, v658437 s ρ ψ (F ψ) ∧ w799124 s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ w829584 _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : w707904 A) (a : w779333 A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def w776300 : Prop := w497402 fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), v658437 s ρ ψ f → w179820 s.X.Ω s.W C ψ →
  ∀ P, w626589 (ht ∘ x) (f P) ≤ (16 * C + 1) * w626589 (ht ∘ s.y) P
def w826379 : Prop := w159674 fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : v419327 K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : v542217 A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def w802107 : Prop := w159674 fun {_ _ A _ _} s => ∀ S : Set (v542217 A), v129616 S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : w207321 A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : w707904 A) (b : w207321 A) (n' : ℕ), IsMonHom f ∧ b ∈ v510590 s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def v015092 (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def w937554 : Prop := w497402 fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  w794653 s.k (ack 5 A.dim) (w595962.w100696 (8 * A.dim) 4) x (w972854 4 s.ε s.θ) τ
def w809085 : Prop := w159674 fun {_ _ A _ c} s => w483981 c.v319926 ∧ ∀ P, c.v599583 P = w626589 (ht ∘ s.y) (up A P)
def w275580 : Prop := w497402 fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, v658437 s ρ ψ f → w179820 s.X.Ω s.W C ψ → ∀ P : v542217 A,
  w878349 s.k (x (f (up A P))) ∧ w626589 (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.v599583 P
def w277387 : Prop := w159674 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (w731930 1 A.dim * finrank ℚ K) B →
  v129616 {P | c.v599583 P ≤ t} → 1 ≤ v015092 A.dim (finrank ℚ K) B * t ∧ w632181 (w972854 4 s.ε s.θ) (v015092 A.dim (finrank ℚ K) B * t)
def w155607 : Prop := w858682.v721114 → v973332 fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.v599583 P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def w752352 : Prop := w159674 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → v129616 {P | c.v599583 P ≤ t} → w632181 (w972854 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.w428201 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ v015092 A.dim (finrank ℚ K) 0 * (H + t + 1)
def w289329 : Prop := w159674 fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, w632181 (w972854 4 s.ε s.θ) H → ∀ ω : w219925 K A.v777681 A.dim,
  ω.v703907 → w439130.w611278.w681870.w002538 ω (H + (ack 31 A.dim : ℕ))
def w416029 : Prop := ∀ (K : w186652) [NumberField K] (A : w864268 K) (H H' : ℝ), (H ≤ H' → w098372 A H → w098372 A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.w428201 w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : w219925 K A.v777681 A.dim, ω.v703907 → w439130.w611278.w681870.w002538 ω H') → w098372 A H
def w350861 : Prop := ∀ (K : w186652) (A : w864268 K) (S S' : Set (v542217 A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → v129616 S → v129616 S'
def w181703 : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  v015092 g d (ack 7 (ack 5 g + w731930 1 g * d)) ≤ ack 11 (g + d)
def w318483 : Prop := v286976
def w309393 : Prop := ∀ (K : w186652) [NumberField K] (A : w864268 K), (∃ m, Nonempty (v106995 A m)) ∧
  ∃ ω : w219925 K A.v777681 A.dim, ω.v703907

end w249175
