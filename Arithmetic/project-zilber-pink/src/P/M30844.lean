import P.M47861
import P.M97442
import P.M03519
import P.M03694
import P.M98585
import P.M34731

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 Matrix MvPowerSeries
open w933418 (v921748 w940399 w932892 v261831 w014786 w277309 v083616 v159054 w015331 w605271 w151962 w488775 w265173 w581013 w733139 w838313 v527894 v025341 w396890 v088177 w132440 w176095 Frame)
open w572068 (v549765 w962288 w710034)
open w464112 (w900565 w703714 w319430 w620892)
section
variable (b b' : ℕ) {D : w063846} (C : D.v410370) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) {T : w534253} (o : w057085 T D) (m : T.w558391)
def w946120 : Prop := (w912200 b fun p v => ∀ M ∈ w015331 D.n p, w007812 v C c 1 1 M 0) ∧
  w053045 b fun p v => ∀ M j : ℕ, M.Coprime p → w007812 v C c 1 1 M j ∧ ∀ δ, w568236 v c 𝔱 δ → w007812 v C c p δ M j
def w470272 : Prop := w946120 b C c 𝔱 ∧ w053045 b fun _ v => w463224 v C c
def v699124 (M r : ℕ) : Prop := w053045 b fun _ v => ∀ Δ x, w243304.w265480 o (w851664 D r M) Δ → o.pr x = c → m.w300491 v.V x → w962158 m v.V Δ x
def w414331 : Prop := w053045 b fun p v => ∀ δ x I τ, w568236 v c 𝔱 (o.mat δ) → o.pr x = c → m.v542217 w340002 x → w082618 m v.V x I τ → ∃ s Φ,
  w931005 m v.V p s δ Φ x I τ ∧ ∀ w, w654877 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.v593690 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → w662836 m v.V w (m.Γ ⊓ w391106 δ m.Γ) y → m.w300491 v.V (s • δ • y) ∧ w682062 m v.V Φ (m.Γ ⊓ w391106 δ m.Γ) y
def w773420 (M r : ℕ) (U : w508236 D.n) : Prop := ∀ x, o.pr x = c → w220291 m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, w123946 b' (ξ i)) ∧ w689164 c o m I U ⊆ Submodule.span ℂ W ∧ w053045 b' fun _ v => (∀ y ∈ D.v460018 U c, w605271 v C y) ∧
    ∀ Δ j j', w243304.w265480 o (w570568 r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.v593690 j f → T.v593690 j' f' →
      (∀ y I τ, w082618 m v.V y I τ → w387077 v.V (τ f) ∧ w387077 v.V (τ f')) → w929671 v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.w300491 v.V y → o.pr y ∈ D.v460018 U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, w082618 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : w911996)
structure Z (R : ℕ) {T : w534253} {D : w063846} (o : w057085 T D) (C : D.v410370) (M : ℕ) (m : T.w558391) : Prop extends w231743 R o 1 C M m where
  eq : C = S.C D
def w652802 (P : ∀ D : w063846, D.v410370 → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → w224615 D R → P D C R
def w501058 (P : ∀ D : w063846, w295602 D.n ℝ → w508236 D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, w269095 D c 𝔱 R → P D c 𝔱 R
def w732234 (P : ∀ D : w063846, D.v410370 → w295602 D.n ℝ → w508236 D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → w269095 D c 𝔱 R → P D C c 𝔱 R
def w576432 (P : ∀ (D : w063846) (_ : D.v410370) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def w823152 (P : ∀ (D : w063846) (𝔱 : w508236 D.n) (_ : v169275.w816339 D 𝔱) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, w452652 ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def w729691 (P : ∀ (D : w063846) (_ : D.v410370) (_ : w295602 D.n ℝ) (_ : w508236 D.n) (_ : ℕ) (T : w534253), w057085 T D → T.w558391 → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, w269095 D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def w722469 (P : ∀ (D : w063846) (_ : w508236 D.n) (T : w534253), w057085 T D → T.w558391 → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, w269095 D (w057085.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → w220291 m R x → P D 𝔱 T o m x R

def w415626 : Prop := ∀ (D : w063846) M R, w224615 D R → v080436 M R → ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Z S (F R) o (S.C D) M m ∧
  v568754.w654877 D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def w233585 : Prop := w576432 S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : w057085 T₁ D₁) m₁ α (z : w295602 D.n ℝ), Z S R o₁ C₁ M₁ m₁ → w599178 R α → w436018 ℝ R z →
  Top.w925012 D₁ D α z → ∃ (T' : w534253) (m' : T'.w558391) (e : Ext m₁ m') (L : w779333 T T'), T'.w878729 ∧ w618418 m' R ∧ w046264 m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = w343542 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.v593690 j f → D₁.w750543 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def w909851 : Prop := w501058 fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (w295602 D.n ℂ), (∀ i j, w123946 (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ v015092 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : w427199 D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ v015092 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def w057177 : Prop := ∀ D 𝔱 R, One D 𝔱 → w269095 D D.y₀ 𝔱 R → ∃ ρ : v169275.w816339 D 𝔱, w452652 ρ (F R)
def w329620 : Prop := w501058 fun _ c 𝔱 R => ∀ U, w014786 c 𝔱 U → ∃ D₁ w141602 φ z, w426908 c 𝔱 U D₁ w141602 φ z ∧ w269095 D₁ D₁.y₀ w141602 (F R) ∧
  w599178 (F R) (φ.map Int.cast) ∧ w436018 ℝ (F R) z
def w243879 : Prop := ∀ D R, w224615 D R → (∃ c, D.w296332 c ∧ w436018 ℝ (F R) c) ∧ (Top.w976102 D → ∃ 𝔱, w269095 D D.y₀ 𝔱 (F R))
def w612598 : Prop := ∀ D R e, w224615 D R → w240050.w705121 D e → (∀ i j, w123946 (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → w427199 D.n ℤ),
  (∀ i, w123946 (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • v083616 (w277309 (Y i))
def w802107 : Prop := w501058 fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ w175992.v893965 c 𝔱 d
def w473056 : Prop := w133799 fun _ m R => Ab (F R) fun _ V => w167885.w803503.w938593 m V
def w876214 : Prop := w652802 S fun D C R => ∀ k : ℕ, (∀ i, D.w387038 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ w976467 (F R), σ a = a) →
  D.v463352 D α → D.v463352 D β → C.w180751 σ x x' u → C.w180751 σ (v159054 α x) x'' u'' → w502244 u u'' α β → ∀ i j,
    σ (C.θ 3 (v159054 α x) i / (D.w825404 (v083616 α) x ^ k * C.θ 3 x j)) = C.θ 3 (v159054 β x') i / (D.w825404 (v083616 β) x' ^ k * C.θ 3 x' j)
def w050441 : Prop := w652802 S fun _ C R => ∀ M, v080436 M R → w536022 C M (F R)

def w337583 : Prop := w445742 fun _ m R => Ab (F R) fun p V => w161820 m V p
def w824585 : Prop := w652802 S fun D C R => Ab (F R) fun p V => ∀ h y, w701186.w851393 C y → w605271 (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ w015331 D.n p, w701186.w265173 V C Q s y
def w726542 : Prop := w652802 S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, w701186.w675108 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, w940399 D D q α ∧ w701186.w675108 ⟨V, h⟩ C (v159054 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (w605271 ⟨V, h⟩ C (v159054 α y) → w605271 ⟨V, h⟩ C y)
def w368567 : Prop := w652802 S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, w701186.w265173 V C Q s y → w605271 (p := p) ⟨V, h⟩ C y
def w270291 : Prop := w576432 S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ w976467 R, σ a = a) → C.w180751 σ y y' u → 0 < N →
  w701186.w816164 (D' := D) o 1 N A → m.v080436 A → w217210 (3 * N) (u (3 * N)) 1 → ∃ Φ, T.w926396 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.v062926 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.w180751 σ (w701186.v749107 o 1 x) (w701186.v749107 o 1 x') v → w217210 (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.w737117 σ Φ A x x'
def w363655 : Prop := w576432 S fun D C M T o m R => (∀ y, D.w296332 y → w436018 ℝ R y → ∃ x, o.pr x = y ∧ w220291 m (F R) x) ∧ w912200 (F R) fun p v => w161820 m v.V p ∧
  (∀ x, w605271 v C (o.pr x) ↔ ∃ t : ℂˣ, m.w300491 v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → w956790 v o m m.Γ {y | w265173 v C h y}) ∧
  (M = 3 → (∀ y y', w933418.w467740 v C 3 0 y y' ↔ ∃ i, w151962 v C i y ∧ w151962 v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.v593690 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.w300491 v.V x → (w265173 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → w794411 v o (M * N) j A → m.w862183 v.V A → w733139 v C (M * N) j ∧
    (∀ x x', w933418.w467740 v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.w217210 v.V A (t • x) (t' • x')) ∧
    ∀ i f, w488775 v C (3 * N) i f → w956790 v o m A {y | w151962 v C i y ∧ v.V.valuation (f y) = 1}

def w375998 : Prop := ∀ D 𝔱 (ρ : v169275.w816339 D 𝔱) M R, w224615 D R → w452652 ρ R → v080436 M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* w427199 D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.w499190 M, μ g = w277309 γ.1) → (∀ γ ∈ D.w499190 M, w277309 γ.1 ∈ Set.range μ) →
      w219439 Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → w940399 D D d η → η * η' = 1 → Commute η (w277309 ρ.ω) →
    v261831 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def w162231 : Prop := w823152 S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.w388782 V
def w790561 : Prop := w823152 S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ w220291 m (F R) x ∧ Ab (F R) fun p V => w161820 m V p ∧ m.w388782 V ∧ m.w300491 V x ∧ (∀ σ, w219439 m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (w565168 (w976467 (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), v169275.w583508 r →
      (∀ j, v261831 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, v169275.w889322 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (w470140 m V j) / r (w470140 m V l)) = (r (w470140 m V j) / r (w470140 m V l)) ^ p)
def v508713 : Prop := w823152 S fun _ 𝔱 ρ M T o m R => w053045 (F R) fun r _ => w912200 (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, w243304.w265480 o (w851664 _ r M) Δ →
  (∀ j, v261831 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, w030224.w997872 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, w243304.v080436 m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def w848704 : Prop := w823152 S fun D _ _ M _ o m R => w053045 (F R) fun r _ => v699124 (F r) D.y₀ o m M r

def w256755 : Prop := w576432 S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', w243304.w265480 o (w851664 D r N) Δ ∧ w243304.w265480 o (w570568 r N U) Δ') ∧ (w912200 (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, w794411 v o (M * N) j A ∧ w243304.v080436 m A ∧ (j = 0 → N ∈ w015331 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → w940399 D D d (o.mat η) → w794411 v o (M * N * d ^ 2) j A' → A' ≤ w391106 η A) ∧
  ∀ c 𝔱, w269095 D c 𝔱 R → w912200 (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → w794411 v o (M * N) j A → w568236 v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.v062926 A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def w692771 : Prop := w576432 S fun _ C M T o m R => w912200 (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.w180751 σ y y' u → w217210 M (u M) 1 → w696799 C o m M σ u Ψ →
  N.Coprime p → w794411 v o (M * N) j A → (∀ f, Ψ f ∈ T.v062926 A ↔ f ∈ T.v062926 A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.v062926 A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → w822690 v N j (w277309 (u (N * p ^ j)) * o.mat d) (o.mat d' * w277309 (u (N * p ^ j)))
def w667309 : Prop := ∀ (D : w063846) M R, w224615 D R → v080436 M R → D.v970510 ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : v921748 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → w940399 D D (p ^ i) δ → w933418.Eqv p 3 δ 1 → p ≠ 3 → w234091.w696482 D u u' → (∀ z : w427199 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → w217210 N (u N * z) (z * u N)) → (∀ N, 0 < N → w773707 v M 1 (N * N₁) 0 δ u → w933418.Eqv p N δ (w277309 (u N))) ∧
    ((∀ j, w773707 v M 1 1 j δ u) → ∀ j, w932892 v D j δ (w277309 (u (p ^ j))))
def w139888 : Prop := ∀ D 𝔱 R, One D 𝔱 → w269095 D D.y₀ 𝔱 R → w053045 (F R) fun p _ => ∀ u u' j, w234091.w696482 D u u' → (∀ a ∈ 𝔱, w234091.w528174 u a a) →
  ∃ (d : ℕ) (θ : w427199 D.n ℚ) (B : w427199 D.n ℤ), d.Coprime p ∧ w940399 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - w277309 (u (p ^ j))) = (p ^ j : ℚ) • w277309 B
def w828008 : Prop := w576432 S fun D C M _ o m R => w912200 (F R) fun p v => (∀ d α y, w940399 D D d α → w605271 v C y → w605271 v C (v159054 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ w015331 D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → w794411 v o (M * N) 0 A → m.w862183 v.V A) → ∀ η, w940399 D D d (o.mat η) → w646443 m v.V (.zpowers η)
def w579120 : Prop := ∀ D (C : D.v410370) 𝔱 R, One D 𝔱 → C = S.C D → w269095 D D.y₀ 𝔱 R → w946120 (F R) C D.y₀ 𝔱
def w988264 : Prop := ∀ D (C : D.v410370) 𝔱 R, One D 𝔱 → C = S.C D → w269095 D D.y₀ 𝔱 R → w053045 (F R) fun _ v => w463224 v C D.y₀
def w220669 : Prop := w732234 S fun _ C c 𝔱 R => w470272 (F R) C c 𝔱
def w240465 : Prop := w576432 S fun D C M _ o m R => ∀ c 𝔱 r, w269095 D c 𝔱 R → w470272 R C c 𝔱 → r.Prime → r ≤ R → v699124 R c o m M r → w414331 (F R) c 𝔱 o m
def w207121 : Prop := w729691 S fun _ C c 𝔱 M _ o m R => w053045 (F R) fun r _ => ∀ U, w014786 c 𝔱 U → w773420 r (F r) C c o m M r U
def w241131 : Prop := w729691 S fun _ _ c _ M _ o m R => w053045 (F R) fun r _ => v699124 (F r) c o m M r
def w557007 : Prop := w729691 S fun _ _ _ _ M _ o m R => w053045 (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → w794411 v o (M * N) j A → m.w862183 v.V A
def v692238 : Prop := w501058 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → w053045 (F R) fun r _ => w053045 (F r) fun p v => (v527894 v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, w014786 c 𝔱 U → v527894 v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.v460018 U c, w605271 v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ w014786 c 𝔱 U → v025341 v (S.C D) r (3 * m) (3 * M) c U
def w142180 : Prop := w501058 fun D _ _ R => (w912200 (F R) fun p v => ∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧ w053045 (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → w733139 v (S.C D) (3 * M) j ∧ w581013 v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → w838313 v (S.C D) (S.C D) (3 * M) j d
def w944551 : Prop := w729691 S fun _ C c 𝔱 M T o m R => M = 3 → w053045 (F R) fun p v => ∀ s δ Φ x I τ w y, w568236 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → w931005 m v.V p s δ Φ x I τ → w654877 m v.V τ w → m.w300491 v.V y → (∀ γ ∈ m.Γ, w662836 m v.V w (m.Γ ⊓ w391106 δ m.Γ) (γ • y) →
    m.w300491 v.V (s • δ • γ • y) ∧ w682062 m v.V Φ (m.Γ ⊓ w391106 δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, w662836 m v.V w (m.Γ ⊓ w391106 δ m.Γ) (γ • y) ∧
      w933418.w196953 v C (o.mat (δ * γ)) (o.pr y)
def w701698 : Prop := w501058 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (w912200 (F R) fun p v => ∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
  w053045 (F R) fun r _ => w053045 (F r) fun _ v => ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ

def w069206 : Prop := ∀ D c 𝔱 M R, w269095 D c 𝔱 R → v080436 M R → w053045 (F R) fun p v => ∀ δ, w568236 v c 𝔱 δ → δ ∈ v549765 D p M δ ∧
  ∃ S : Finset (w427199 D.n ℚ), S.card < 2 * p ^ w293545 D.L D.y₀ ∧ ∀ β ∈ v549765 D p M δ, ∃ t ∈ S, t ∈ v549765 D p M δ ∧ ∃ γ ∈ D.w499190 M, β = t * w277309 γ.1
def w986006 : Prop := w576432 S fun D _ M T o m R => ∀ c 𝔱, w269095 D c 𝔱 R → w053045 (F R) fun p v => ∀ δ, w568236 v c 𝔱 (o.mat δ) →
  o.mat δ ∈ v549765 D p M (o.mat δ) ∧ w962288 m.Γ (o.mat ⁻¹' v549765 D p M (o.mat δ)) (2 * p ^ T.n)
def w943397 : Prop := w576432 S fun D C M _ o m R => ∀ c 𝔱, w269095 D c 𝔱 R → w470272 R C c 𝔱 → w053045 (F R) fun p v => ∀ δ η x (d : ℕ), w568236 v c 𝔱 (o.mat δ) →
  o.pr x = c → m.v542217 w340002 x → d.Coprime p → w940399 D D d (o.mat η) → m.w300491 v.V (η • x) → ∃ η', w940399 D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ v549765 D p M (o.mat δ) ∧ w710034 m v.V p (η • x) (η' • x)
def w296086 : Prop := w732234 S fun D C c 𝔱 R => w053045 (F R) fun _ v => ∀ δ, w568236 v c 𝔱 δ →
  w933418.Stab v C 1 {β | ∃ γ ∈ D.w499190 3, ∃ γ' ∈ D.w499190 3, β = w277309 γ'.1 * (δ * w277309 γ.1)}
def w597563 : Prop := w729691 S fun _ C c 𝔱 M T o m R => M = 3 → w053045 (F R) fun p v => ∀ δ x y i, w568236 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.w300491 v.V y → w882884.w183498 m v.V p δ x y → w933418.w196953 v C (o.mat δ) (o.pr y)
def w824036 : Prop := w729691 S fun _ C c 𝔱 M _ o m R => M = 3 → w053045 (F R) fun _ v => ∀ δ, w568236 v c 𝔱 (o.mat δ) → w572068.w348785 v C o m δ
def w836032 : Prop := w501058 fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : w427199 D.n ℚ), d ≤ F R ∧ w940399 D D d δ₀ ∧ v159054 δ₀ c = c ∧ ∀ p (v : v921748 p) m δ, p.Prime → ¬ p ∣ d →
  v261831 v 𝔱 m (Complex.I • v337716 c) δ → v159054 δ c = c ∧ ∀ (s : v088177) E (k : w427199 s.N v.V), Frame s c E → E * v083616 δ₀ = k.map (↑) * E →
    ∃ g : w427199 s.N v.V, (p : ℂ) • (E * v083616 δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def w364640 : Prop := w722469 S fun D 𝔱 _ o m x R => ∀ ε, w900565 (S.C D) o m ε → ∀ (s : v088177) l (H : w581521.w692049.w555103 s.N l) μ N₀ K
  (𝒢 : Set (w132440 (S.C D) s K N₀)), w703714 s H μ → v721114 s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : v921748 p) r m₀ δ, w319430 (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, w933418.w889322 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, w933418.w702175 v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def w053719 : Prop := w722469 S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ w912200 (F R) fun p v =>
  (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    (w565168 (w976467 (F R)) v.V p → ∃ δ, w396890 v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ w620892 o m v.V p δ x)
def v011509 : Prop := w576432 S fun D C M _ o m R => M = 3 → ∀ s K ε (W : w167885.w128585 D C s K) ψ l (H : w581521.w692049.w555103 s.N l) N, w167885.w445784 o m ε W ψ → w976467 (F R) ≤ K →
  w167885.w568236 (w167885.w128585.w706838.act (W := W) (H := H) (N := N)) ∧ w167885.w568236 (w167885.w128585.w706838.w955998 (W := W) (H := H) (N := N))
def w248785 : Prop := ∀ D R, w224615 D R → Top.w976102 D → ∃ c ≤ F R, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).w180751 σ y y u → w217210 N (u N) 1

end w399838.M
