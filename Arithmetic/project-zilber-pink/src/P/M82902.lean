import P.M71291

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253

variable {T : w534253} (m m' : T.w558391) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[w340002] T.R)
def w899098 : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure w230289 : Prop where
  w113447 : T.w878729 ∧ w161820 m V p ∧ w161820 m' V p ∧ m.w388782 V
  pb : w497977 s g Φ ∧ s.1 ∈ w340002 ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : w899098 m' m g⁻¹ ≤ p + 1
def w812906 (x : T.X) : Prop := m.w300491 V x ∧ m'.w300491 V (s • g • x)
abbrev w476996 : Set T.R := .range fun j => Φ (m'.z j)
def w569763 : Prop := ∀ (T : w534253) (m m' : T.w558391) V p s g Φ, w230289 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.v878938 V (w601501 Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.v878938 V w ∧ w435135 V fun K π =>
    w022940 (w925012 T K (w476996 m' Φ)) (w925012 T K (w476996 m' Φ ∪ .range m.z)) w p (v990159 T π) fun i => T.ι (m.z i)) ∧
  ∀ x, w812906 m m' V s g x → ∃ w, m'.v878938 V (w601501 Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def w642110 : Prop := ∀ (T : w534253) (m m' : T.w558391) V p s g Φ x, w230289 m m' V p s g Φ → w812906 m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def w583508 (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.v657442 V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def w470140 (m : T.w558391) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def w861256 (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.v593690 (d + j) a.1 ∧ T.v593690 d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def w478512 (τ : T.R →ₐ[w340002] v071449 T ℂ) : Prop := ∀ a', w387077 V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → w943200 V (τ (Φ a'.1 * b.1 - a.1))
def w141995 (N : ℕ) : Prop := (∀ j, w861256 r 1 (φ (r' (w470140 m' V j)))) ∧ w943908 φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.w220534 V ⊤}) = r '' {a | a.1 ∈ T.w220534 V ⊤}
structure w727035 : Prop where
  pb : w497977 s g Φ
  w031609 : ∃ w, m.v878938 V w ∧ m'.v878938 V (w601501 Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  w656176 : w141995 r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, w497977 s (γ' * g * γ) Φ' → w082618 m V x I τ → m'.w300491 V (s • (γ' * g * γ) • x) →
    w478512 Φ' r r' φ τ
def w914087 (P : ∀ (T : w534253) (m m' : T.w558391) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  w161820 m V p → w161820 m' V p → w583508 r → w583508 r' → P T m m' V p κ κ' r r'
def w672629 : Prop := ∀ (T : w534253) (m m' : T.w558391) V p s g Φ, w230289 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ w925012 T ⊤ (.range m.z ∪ w476996 m' Φ) → (∀ w, m'.v878938 V (w601501 Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.v878938 V w ∧ T.ι f ∈ w ∧ w435135 V fun K π => ∀ y ∈ w925012 T K (.range m.z ∪ w476996 m' Φ), y ∈ w →
      ∃ a ∈ w925012 T K (.range m.z), w.valuation (y - a) ≤ w.valuation (v990159 T π)) →
  ∀ x I τ, w082618 m V x I τ → m'.w300491 V (s • g • x) → w387077 V (τ f)
def w682469 : Prop := w914087 fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', w230289 m m' V p s g Φ → w230289 m' m V p s' g⁻¹ Φ' →
  w812906 m m' V s g x → w812906 m' m V s' g⁻¹ x' → ∃ φ, w727035 p s g Φ r r' φ
def w720146 : Prop := w914087 fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.w558391) (w976281 : Type) [Field w976281] (r'' : m''.A V ⊤ →+* w976281)
  s g Φ φ x I τ Φ' (φ' : w976281 →+* κ') I' τ', w497977 s g Φ → w082618 m V x I τ → w478512 Φ r r' φ τ → w082618 m' V (s • g • x) I' τ' →
    w478512 Φ' r' r'' φ' τ' → w478512 (Φ'.trans Φ) r r'' (φ.comp φ') τ
def w971083 : Prop := w714109 fun T m V _ => ∀ w, m.v878938 V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.v657442 V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def v592540 {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure w927134 (c : m.κ →₀ ℕ) (I : w529675 m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (w470140 m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (w470140 m V (I i))) * χ (D i y)
  jac : ∀ (I' : w529675 m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (w470140 m V (I' b)))).det ^ T.k
  w664255 : ∀ j y, w861256 r j y → ∑ i, r (w470140 m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = v674267 m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    w268332 m x I τ → τ h.1 ^ N * v592540 i (τ a.1) = τ b.1
def w606014 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def w507291 : Prop := w914087 fun T m _ V p _ _ _ _ r _ => T.w878729 → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = v674267 m c I → r h ≠ 0 → ∃ D, w927134 p r c I D
def w876214 : Prop := w914087 fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = v674267 m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def w157879 : Prop := w914087 fun T m m' V _ κ κ' _ _ r r' => T.w878729 → m.w388782 V → m'.w388782 V → ∀ χ : κ' →+* κ, w141995 r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ w861256 r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (w470140 m' V j)))
def w028416 : Prop := w914087 fun T m m' V p κ κ' _ _ r r' => T.w878729 → m.w388782 V → m'.w388782 V → ∀ φ : κ' →+* κ, w141995 r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (w470140 m' V j) / r' (w470140 m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, w141995 r r' χ 1 ∧ (∀ y, w861256 r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (w470140 m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (w470140 m V i))
def w913123 : Prop := ∀ (T : w534253) (m : T.w558391) K π s, m.v282432 K → ∃ (d : ℕ) (D : T.R), T.v593690 d D ∧ ∀ K' V p, K ≤ K' → m.v282432 K' →
  m.w767388 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), w583508 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, w861256 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.v593690 (d + j) a.1 ∧ r D' * b = r a
def w642728 (m : T.w558391) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.v593690 d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.v657442 V ⊤
def w250404 : Prop := ∀ (T : w534253) (m : T.w558391) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.v542217 w340002 x) →
  (∀ f ∈ T.v062926 m.Γ, T.v593690 d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ w274932 fun _ V => w642728 m V d S₀ ∧ ∀ x ∈ S₀, m.w300491 V x
def w253276 (m : T.w558391) (x : T.X) (v : Fin T.n → T.R →ₗ[w340002] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure w889322 (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[w340002] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, w727035 p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.w300491 V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), w253276 m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def w112583 : Prop := w914087 fun T m _ V p _ _ _ _ r _ => T.w878729 → ∀ x s δ Φ φ, w889322 p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  w141995 r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (w470140 m V j) / r (w470140 m V l)) = y ^ p
def w600981 : Prop := w914087 fun T m _ V p _ _ _ _ r _ => T.w878729 → m.w388782 V → ∀ x s δ Φ φ, w889322 p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, w861256 r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.v593690 (d + 1) a.1 ∧ r D * b = r a) → w642728 m V (d + 2) S →
  (∀ y ∈ S, m.w300491 V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (w470140 m V j) / r (w470140 m V l)) = (r (w470140 m V j) / r (w470140 m V l)) ^ p

end w581521.v169275
