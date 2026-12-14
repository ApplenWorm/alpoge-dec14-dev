module
public import P.M44687

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial IntermediateField

def w313858 {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev w947883 {s : ℕ} (Θ : w658516 s) : w246491 s := (w932981 s)⟮(Θ : w384117 s)⟯
open Classical in
def w892626 {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : w246491 s}
def w640233 {w421579 : Type} (v : w421579 → K) (β : Fin s → Option w421579) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (w577011 K j) (w109198 v β)
structure w295194 {w421579 : Type} [DecidableEq w421579] (𝒟 : w297992 K) (v : w421579 → K) (X b : ℕ) (S : Finset (Fin s → Option w421579)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  w822129 : root.1 = fun _ => none
  w783438 : ∀ β : S, 𝒟.det (w109198 v β) ≠ 0 ∧ v721114 X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (w640233 v β (pos β)) (P β) = 0 ∧
    aeval (w640233 v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (w640233 v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (w109198 v (par β)) * aeval (w640233 v β (pos β)) (pderiv none (P β)) =
      -(aeval (w640233 v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (w109198 v β))
  full : ∀ H : Fin s → w421579, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def w342508 (ζ : K) (x : Fin d → K) (b : v719381 d) : K := w892626 (b.val ζ x)
def w180996 (β : S) (i : Fin s) : w747716 d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def w132744 (i : Fin d) : w747716 d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def w354657 : w747716 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def w787979 (β : S) (k : Fin 3) : w747716 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def w295194.v220501 {𝒟 : w297992 K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : w295194 𝒟 (w342508 ζ x) X b S) (φ : w747716 d s S) : K :=
  let a : K := φ.2.elim (w577011 K) <| Sum.elim (w342508 ζ x) <| Sum.elim (fun c => w892626 (c.v929462 ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => w892626 (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![w892626 (aeval (w640233 (w342508 ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        w892626 (aeval (w640233 (w342508 ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, w109198 (w342508 ζ x) p.1 i) / 𝒟.det (w109198 (w342508 ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def w647568.conj {X b s d t c} (𝔽 : w647568 X b s d t c) (i : Fin d) : w947883 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : w947883 𝔽.Θ)
def w647568.w579535 {X b s d t c} (𝔽 : w647568 X b s d t c) : w947883 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def w552547 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : w647568 X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : v719381 d, w046834 X (G b) (w342508 𝔽.w579535 𝔽.conj a) ∧ w046834 X (G b) (w892626 (a.v929462 𝔽.w579535 𝔽.conj))
def w675444 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : w647568 X b₀ s d t c) (𝒟 : w297992 (w947883 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : w295194 𝒟 (w342508 𝔽.w579535 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.v220501 φ ≠ 0 ∧ w046834 X (G b) (𝒯.v220501 φ)
structure w807485 {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : w658516 s} {f : w747716 d s S → w947883 Θ} (R : v540362 X b Θ f)
    (𝓜 : v827334 Empty s (w747716 d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (w222586 s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (w222586 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = w180996 ∧ 𝓜.w353116 = fun β => w787979 β 2
def w893781 : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : w658516 s) (𝒟 : w297992 (w947883 Θ)) (ζ : w947883 Θ) (x : Fin d → w947883 Θ) (S : Finset (Frame d s))
  (𝒯 : w295194 𝒟 (w342508 ζ x) X b₁ S) (R : v540362 X b₂ Θ 𝒯.v220501), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.v220501 φ ≠ 0) →
  ∃ 𝓜 : v827334 Empty s (w747716 d s S) S, w158794 X n 𝓜 ∧ 𝓜.w165908 Empty.elim ∧ w807485 R 𝓜
def w072139 : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : w647568 X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : w747716 d s S → w947883 𝔽.Θ) (R : v540362 X b 𝔽.Θ f)
  (𝓜 : v827334 Empty s (w747716 d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → w807485 R 𝓜 → 𝓜.w165908 Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (w132744 i) = 𝔽.conj i) → f w354657 = 𝔽.w579535 →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (w947883 𝔽.Θ × L)),
    w191277 𝓜 n t L ϑ ∧ w313858 Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (w132744 i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ w354657) d.factorial
def w405337 : Prop := ∀ (X b s d : ℕ) (K : w246491 s) (𝒟 : w297992 K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : w295194 𝒟 (w342508 ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : w747716 d s S → L),
  w313858 Γ → (∀ φ, 𝒯.v220501 φ ≠ 0 ∧ (𝒯.v220501 φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w w354657) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = w577011 K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), w597018 (w w354657) (fun i => w (w132744 i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → v719381 d, v882934 (w w354657) (fun i => w (w132744 i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (w180996 β a) = (H (π a)).val (w w354657) fun i => w (w132744 i)) ∧
      (w (w787979 β 2) * v882934 (w w354657) (fun i => w (w132744 i)) g H) ^ 2 = 1
def w432925 : Prop := ∀ G : ℕ → ℕ, Monotone G → w287648 → w689631 → w797187 G → w352716 → w591980 G → w971394 G →
  w552547 G → w675444 G → w893781 → w072139 → w405337 → w949550 w344966

def w755300 : Prop :=
  w287648 → w352716 → w949550 w945755 → w949550 w017585 → w949550 w552547

def w231533 : Prop :=
  w689631 → w287648 → w949550 w945755 → w949550 w552547 → w949550 w675444

def w151318 : Prop := w083998 → w072139

def w757297 : Prop := v389074 → w485880 → w281935 → w496856 → w405337

end w439130.w966260.w930355
