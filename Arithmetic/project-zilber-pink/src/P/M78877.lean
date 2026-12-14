import P.M71329
import P.M24435
import P.M61594
import P.M88254

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 Matrix MvPolynomial
open w933418 (v921748 w940399 v261831 w277309 v159054 w015331 w605271 w581013 w733139 w838313 w396890)

def w976467 (b : ℕ) : w559729 := .adjoin ℚ {z | w123946 b z}
def w912200 (b : ℕ) (P : ∀ p, v921748 p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def w053045 (b : ℕ) (P : ∀ p, v921748 p → Prop) : Prop := w912200 b fun p v => w565168 (w976467 b) v.V p → P p v
section
variable {T : w534253} (m : T.w558391) (R : ℕ)
def w594299 (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def w467740 (f : T.R) : Prop := ∃ P : MvPolynomial m.κ w340002, v071449 R P ∧ f = aeval m.z P
def v785579 (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, w467740 m R (Q.coeff i)) ∧ Q.eval f = 0
def v132643 : Prop := w524132 R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ w671894 R (· ∈ Set.range (w594299 m))
def w618418 : Prop := v132643 m R ∧ ∀ I, w467740 m R (m.J I)
def w220291 (x : T.X) : Prop := w436018 ℂ R (w594299 m x)
def w413139 (m' : T.w558391) (g : T.G) : Prop := ∀ j, v785579 m R (T.ρ g⁻¹ (m'.z j))
def v893965 (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def w046264 {T₀ : w534253} (m₀ : T₀.w558391) (L : w779333 T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, v785579 m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : w911996)
def w133799 (P : ∀ T : w534253, T.w558391 → ℕ → Prop) : Prop := ∀ T m R, v132643 m R → P T m R
def w445742 (P : ∀ T : w534253, T.w558391 → ℕ → Prop) : Prop := ∀ T m R, w618418 m R → P T m R

def w758404 : Prop := K.w662836 ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), w816339 ℂ R a b → w816339 ℂ R (a, b) c → w816339 ℂ (F R) a c
def v003300 : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ w340002)), w524132 R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, v071449 R (A i j)) → Ab (F R) fun _ V => ∀ L, w976467 R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap w340002 ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def w273120 : Prop := w133799 fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ w340002 →ₐ[w340002] T.R) = .span {P | v071449 (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, v893965 ξ) ∧ (∃ x, w220291 m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent w340002 x ∧ ∀ i, IsIntegral (Algebra.adjoin w340002 (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin w340002 (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin w340002 (insert (∑ i, s i • m.z i) (Set.range x))
def w530540 : Prop := w133799 fun T m R => ∀ f, (∀ ξ, v893965 ξ → w816339 ℂ R (w594299 m ξ) (T.ev ξ f) → v785579 m (F R) f) ∧ (v785579 m R f →
  (∀ x, w816339 ℂ (F R) (w594299 m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.v593690 j f → f ∈ T.v062926 m.Γ → w467740 m (F R) f) ∧
    ∃ A, w243304.v080436 m A ∧ f ∈ T.v062926 A ∧ A.relIndex m.Γ ∣ R.factorial)
def w447751 : Prop := w133799 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, v785579 m R (u i)) →
  w671894 (F R) (· ∈ Set.range fun x => (w594299 m x, fun i => T.ev x (u i)))
def w036667 {T : w534253} (m : T.w558391) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin w340002 (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin w340002 (Set.range m.z ∪ Set.range a)
def w558999 (P : ∀ (T : w534253) (_ : T.w558391) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := w133799 fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, v785579 m R (a i) ∧ ∃ j ≤ R, T.v593690 j (a i)) → P T m R ι a
def w450513 : Prop := w558999 fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, w036667 m a u ∧ v785579 m (F R) u ∧ ∃ j ≤ F R, T.v593690 j u) ∧
  ∀ f, w036667 m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def w466965 : Prop := w558999 fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.v593690 j (u i) ∧ w036667 m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : w340002, c ≠ 0 ∧ ∀ i, v785579 m (F R) (c • u i)
def w951829 : Prop := w133799 fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), v893965 ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  w816339 ℂ R (w594299 m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → w816339 ℂ (F R) (w594299 m ξ) (e (T.w907786 t' / T.w907786 t))

def w536639 : Prop := w445742 fun T m R => ∃ π s d D, d ≤ F R ∧ T.v593690 d D ∧ ∀ b, F R ≤ b → m.v282432 (w976467 b) ∧ Ab (F b) fun p V => m.w767388 V (w976467 b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), v169275.w583508 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, w861256 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.v593690 (d + j) a.1 ∧ r D' * b = r a
def w830746 : Prop := w133799 fun T m R => (∀ m' g, v132643 m' R → w413139 m R m' g → w413139 m' (F R) m g⁻¹ ∧ (∀ f, v785579 m' R f → v785579 m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, w220291 m R x → w220291 m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.v463352 V m' g) ∧ (∀ x, w220291 m R x → Ab R fun _ V => m.w300491 V x) ∧
    (m.w388782 ⊤ → Ab (F R) fun _ V => m.w388782 V)
def w675701 : Prop := w133799 fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → v785579 m R f → (∀ i, v785579 m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → w274932 P → Ab (F R) P
def w250404 : Prop := w133799 fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, w220291 m R x) →
  (∀ f ∈ T.v062926 m.Γ, T.v593690 d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => w642728 m V d X
def w868536 : Prop := w133799 fun T m R => Ab (F R) fun _ V => ∀ x (k : w559729) (σ : ℂ ≃+* ℂ), m.w300491 V x → m.v542217 k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ w976467 (F R), σ a = a) → σ ∘ w594299 m x = w594299 m x →
    ∀ f, v785579 m R f → σ (T.ev x f) = T.ev x f
def w792789 : Prop := w133799 fun T₁ m₁ R => ∀ (T : w534253) (m : T.w558391) (L : w779333 T T₁), v132643 m R → w046264 m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.w300491 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.w300491 V (t • L.l y)
def w111551 : Prop := w133799 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → w413139 m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.v062926 m.Γ, T.v593690 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.v062926 m.Γ, T.v593690 j f →
    (∀ w : List T.G, w.length ≤ v023688 (w733626 F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure w231743 (R : ℕ) {T : w534253} {D D' : w063846} (o : w057085 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.v410370) (M : ℕ) (m : T.w558391) : Prop where
  sz : w224615 D R ∧ w224615 D' R ∧ v080436 M R ∧ w618418 m R ∧ ∃ d, w940399 D D' d α
  is : Is o α C M m
  w083164 : ∀ σ y y' u, (∀ a ∈ w976467 R, σ a = a) → C.w180751 σ y y' u → w217210 M (u M) 1 → ∃ Φ, T.w926396 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.w499190 N, α * o.mat g = w277309 γ.1 * α → g ∈ A) → ∀ x x' v,
      C.w180751 σ (v159054 α (o.pr x)) (v159054 α (o.pr x')) v → w217210 (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.w737117 σ Φ A x (s • x')
def w930257 : Prop := ∀ (D : w063846) R (l : ℕ) (D' : Fin l → w063846) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → w224615 D R →
  (∀ i, (∃ d, w940399 D (D' i) d (α i)) ∧ w224615 (D' i) R ∧ v080436 (M i) R) →
    ∃ (T : w534253) (o : w057085 T D), ∀ i, ∃ m, w231743 (F R) o (α i) (S.C (D' i)) (M i) m
def w342847 : Prop := ∀ R T D D' (o : w057085 T D) α M m, w231743 R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (w063846.n D'')) (Fin (w063846.n D')) ℚ), w231743 R o β (S.C D'') M' m' → w599178 R η →
  η * α = β * o.mat g → w413139 m (F R) m' g) ∧ ∀ y, D'.w296332 y → w436018 ℝ R y → ∃ x, v159054 α (o.pr x) = y ∧ w220291 m (F R) x
def w944105 (P : ∀ (D : w063846) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → ℕ → Prop) : Prop := ∀ D M T o m R, w231743 R o 1 (S.C D) M m → P D M T o m R
def w452652 {D : w063846} {𝔱 : w508236 D.n} (ρ : v169275.w816339 D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ w234091.w591806 𝔱 R ∧ (∀ i, w436018 ℂ R (ρ.e i)) ∧ w599178 R (w277309 ρ.ω)
def w269095 (D : w063846) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) (R : ℕ) : Prop := w224615 D R ∧ w933418.w524132 D c 𝔱 ∧ w436018 ℝ R c ∧ w234091.w591806 𝔱 R
def w254529 : Prop := w944105 S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : w057085 T₁ D₁) m₁ α (z : w295602 D.n ℝ), w231743 R o₁ 1 (S.C D₁) M₁ m₁ → w599178 R α → w436018 ℝ R z →
  Top.w925012 D₁ D α z → w271790 D₁ D α z → ∃ (T' : w534253) (m' : T'.w558391) (e : Ext m₁ m') (L : w779333 T T'), T'.w878729 ∧ w618418 m' R ∧ w046264 m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = w343542 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.v593690 j f → D₁.w750543 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def w018011 : Prop := ∀ D 𝔱 (ρ : v169275.w816339 D 𝔱) M r (w : v921748 r) (δ : Fin ρ.r → w427199 D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, v261831 w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.w750543 f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.w499190 M, f (v159054 t (v089970 γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def w978167 : Prop := w944105 S fun D _ T o m R => ∀ 𝔱 (ρ : v169275.w816339 D 𝔱), w452652 ρ R → ∃ x, o.pr x = D.y₀ ∧ w220291 m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.v062926 m.Γ,
  T.v593690 d f → (∀ g, w599178 (F R) (o.mat g) → Commute (o.mat g) (w277309 ρ.ω) → T.ev (g • x) f = 0) → f = 0
def w550986 : Prop := ∀ D c 𝔱 R, w269095 D c 𝔱 R → ∃ s : Finset (w427199 D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, w599178 (F R) a ∧ ∃ d, w940399 D D d a) ∧
  w912200 (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → w940399 D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * w933418.v083616 g⁻¹ * w933418.v083616 a * D.pm c +
    (1 - D.pm c) * w933418.v083616 g⁻¹ * w933418.v083616 a * (1 - D.pm c)).det = 1
def w349446 : Prop := ∀ D c 𝔱 R r (w : v921748 r) m h δ, w269095 D c 𝔱 R → r.Prime → r ≤ R → w940399 D D r δ → v261831 w 𝔱 m h δ → w599178 (F R) δ
def w343389 : Prop := ∀ (D : w063846) M R, w224615 D R → v080436 M R → D.v970510 ⊤ D.y₀ → ∀ i, ∃ (s : Finset (w473129 D.n)) (c : w473129 D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.w499190 M ∧ w123946 (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • w430843 γ
open NumberField in
def w568767 : Prop := ∀ R (L : w559729) [NumberField L] [IsTotallyComplex L] (m : ℕ), w524132 R → L ≤ w976467 R → 0 < m → m ≤ R → w053045 (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def w804198 : Prop := ∀ D c 𝔱 m R, w269095 D c 𝔱 R → 0 < m → m ≤ R → w053045 (F R) fun _ v => ∀ h, w189078 𝔱 h → ∃ δ, v261831 v 𝔱 m h δ
def w453791 : Prop := ∀ R, w524132 R → (w912200 (F R) fun p v => (∀ a ∈ w976467 R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, w335949 v.V 1 σ ∨ (w565168 (w976467 R) v.V p ∧ w335949 v.V p σ) → ∀ a ∈ w976467 R, σ a = a) ∧ ∃ (r : ℕ) (w : v921748 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ w565168 (w976467 R) w.V r
def w481760 : Prop := ∀ (D : w063846) c M R, w224615 D R → v080436 M R → D.w296332 c → w436018 ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ w976467 (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).w180751 σ c c u) ∧ ∀ u, (S.C D).w180751 σ c c u → w217210 M (u M) 1
def w041772 : Prop := ∀ (D : w063846) q R β, w224615 D R → q ≤ R → w940399 D D q β → ∃ γ ∈ D.w499190 3, w599178 (F R) (w277309 γ.1 * β)

def w588762 : Prop := ∀ D D' R, w224615 D R → w224615 D' R → w912200 (F R) fun p v =>
  (∀ M ∈ w015331 D.n p, w733139 v (S.C D) (3 * M) 0 ∧ ∀ d ∈ w015331 D.n p, w838313 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, w940399 D D' d α → w605271 v (S.C D) y → w605271 v (S.C D') (v159054 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → w605271 v (S.C D) y
def w775030 : Prop := ∀ D c 𝔱 m R, w269095 D c 𝔱 R → 0 < m → m ≤ R → (w912200 (F R) fun p v => ∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
  w053045 (F R) fun r _ => w053045 (F (R + r)) fun _ v => ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ
open w933418 in
def v824674 (Z : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K N}, ℕ → Set (w132440 C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, w269095 D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : v088177) (l : ℕ) (H : w581521.w692049.w555103 s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : w559729) (𝒢 : Set (w132440 (S.C D) s K N₀)), w464112.w703714 s H μ ∧ v721114 s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ w976467 (F R) ∧ Z (F R) 𝒢 ∧ w176095 (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧ (w565168 K v.V p →
      ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧ (w153377 v → ∃ 𝒜 Φ, w241921 v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end w399838.M
