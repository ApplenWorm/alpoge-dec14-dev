import P.M41489
set_option autoImplicit false

namespace w858682.P
end w858682.P
namespace w438756.P
open w858682 w858682.P
variable [v139598]
open MvPolynomial IntermediateField w955610 E291425 Matrix w740347 w456828 w439130.V.w618655
open Fintype (card)
noncomputable section
def w001209 {A : Type} [CommRing A] {M e : ℕ} (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) : A :=
  ∑ μ, c μ * if ∑ l, (μ l : ℕ) = e then ∏ l, x l ^ (μ l : ℕ) else 0
variable {M κ δ k j G : ℕ} {U : ℝ} {D : w886607 M κ δ} (R : w805183 D k j G U)
def v512875 {A : Type} [CommRing A] {m : ℕ} (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o : Option (Fin R.s) × (Fin m → Fin (M + 1))) : A :=
  o.1.elim 1 (v ∘ .inl) ^ ((R.s + 1) * δ ^ ν) * ∏ i, (fun x l => w001209 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) (o.2 i) ^ w
def w899098 (m : ℕ) : Fin R.q ⊕ Fin m × Fin κ → Fin R.s ⊕ Fin m × Fin (M + 1) := Sum.map R.S fun p => (p.1, R.e p.2.succ)
structure w892023 (m g₁ g : ℕ) where
  L : Type
  [w397363 : Field L]
  [cl : IsAlgClosed L]
  [w532367 : CharZero L]
  v : Fin R.s ⊕ Fin m × Fin (M + 1) → L
  n : ℕ
  w385141 : Fin (n + 1) → Derivation ℚ L L
  S : Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ
  w074208 : w963519 ℚ w385141 (v ∘ w899098 R m ∘ S)
  w002935 : B.w889322 g (v ∘ w899098 R m ∘ S) v
  spec : ∀ z : Fin m → w480226 M, (∀ i, D.I ≤ w001567 w687479 (z i) ∧ z i (R.e 0) = 1 ∧ eval (z i) R.Δ ≠ 0) →
    w440010 v (Sum.elim (fun i => (R.b i : w687479)) z.uncurry)
  E : ℕ
  (r w : Fin 2 → ℕ)
  le : E + r 0 + r 1 ≤ g₁
  pos : 0 < r 0
  w858843 : ∀ a, w a ≤ (M + 1) * (R.t + δ + 3)
  c : ∀ a, Fin (r a) → (Fin (M + 1) → Fin (E + 1 + a + 1)) → MvPolynomial (Fin R.s) ℚ
  P : ∀ a, Fin (r a) → Fin m → L
  hP : ∀ a l i, P a l i = w001209 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l))
  i₀ : Fin m
  w996693 : Fin (r 1) → Fin (M + 1) × Fin (r 0)
  w829616 : ∀ l, P 1 l i₀ = v (.inr (i₀, (w996693 l).1)) * P 0 (w996693 l).2 i₀
  d : Fin (M + 1) × Fin (r 0) → Option (Fin (r 1)) → MvPolynomial (Fin R.s) ℚ
  hd : ∀ u, aeval (v ∘ .inl) (d u none) ≠ 0 ∧ aeval (v ∘ .inl) (d u none) * (v (.inr (i₀, u.1)) * P 0 u.2 i₀) =
    ∑ l, aeval (v ∘ .inl) (d u (some l)) * P 1 l i₀
  em : ∀ a, Fin (r a) → Fin m
  ind : ∀ a, (of fun i l => P a l (em a i)).det ≠ 0
  C : ∀ a, (Fin m → Fin (r a)) → (Fin m → Fin (r a)) → MvPolynomial (Fin R.s) ℚ
  det : ∀ a, (of fun J J' => aeval (v ∘ .inl) (C a J J')).det ≠ 0
  p : Option (Σ a, Fin m → Fin (r a)) → MvPolynomial (Fin R.s ⊕ Fin m × Fin (M + 1)) ℚ
  ne : ∀ o, aeval v (p o) ≠ 0
  prop : ∀ a J J', aeval v (p (some ⟨a, J⟩)) * ∑ T, aeval (v ∘ .inl) (C a J' T) * ∏ i, P a (T i) i =
    aeval v (p (some ⟨a, J'⟩)) * ∑ T, aeval (v ∘ .inl) (C a J T) * ∏ i, P a (T i) i
  deg : (∀ a l μ, (c a l μ).totalDegree ≤ g) ∧ (∀ u o, (d u o).totalDegree ≤ g) ∧ (∀ a J J', (C a J J').totalDegree ≤ g) ∧
    ∀ o, (p o).totalDegree ≤ g
  reg : ∀ a J, w799124 w385141 (aeval v (p (some ⟨a, J⟩)) / aeval v (p none)) (δ ^ m) (w874281 · (v512875 R (w a) m v))
attribute [instance] w892023.w397363 w892023.cl w892023.w532367
def w113447 (e l : ℕ) (x : Fin l → w480226 M) : Prop := ∃ (c : Fin l → w687479) (z : Fin l → Fin (M + 1) → v641076), (∀ i, c i ≠ 0 ∧
  (x i = c i • fun l => (z i l : w687479)) ∧ (fun l => (z i l : w687479)) ∈ D.P e ∧ z i (R.e 0) = 1 ∧ eval (fun l => (z i l : w687479)) R.Δ ≠ 0) ∧
    ¬ w536890 e (Sum.elim R.b z.uncurry ∘ w899098 R l)
def w317678 (P : ∀ {M κ δ k j G : ℕ} {U : ℝ} {D : w886607 M κ δ}, w805183 D k j G U → Prop) : Prop :=
  ∀ M κ δ k j G U (D : w886607 M κ δ) (R : w805183 D k j G U), M + δ ≤ k → k ≤ j → P R
def w714334 (g : ℕ) : Prop := ∃ (A : v393366 R.I) (w : Fin 2 → ℕ), A.e + A.r 0 + A.r 1 ≤ g ∧ (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧
  (∀ a l α, ∃ p : MvPolynomial (Fin R.s) ℚ, p.totalDegree ≤ g ∧ (A.P a l).coeff α = aeval R.β p) ∧ (∀ l, ∃ i l', A.P 1 l = X i * A.P 0 l') ∧
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) R.Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L]
    [CharZero L] n w385141 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), w963519 ℚ w385141 y → v658437 R.I κ x →
    (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      w799124 w385141 (η * (C.map (algebraMap R.Ω L) *ᵥ w401430 (A.P a) x) J) (δ ^ ν) (w874281 · (v512875 R (w a) ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
def w461908 : Prop := w317678 fun {_ _ _ _ j _ _ _} R => w714334 R (T 50 j)
def w802107 : Prop := w317678 fun {_ _ _ _ j _ _ _} R => ∀ m, T 50 j ≤ m → w714334 R (T 50 j) → Nonempty (w892023 R m (T 50 j) (T (9 * m + 120) m))
def w697402 : Prop := w317678 fun {M _ _ k _ G _ D} R => ∀ e ≤ G, w113447 R e 0 Fin.elim0 ∧ ∀ l x, w113447 R e l x →
  ∃ H, D.w932892 (T 14 (e + k + (l + 1) * M)) H ∧ ∀ z ∈ D.P e, eval z H ≠ 0 → w113447 R e (l + 1) (Fin.snoc x z)
def w851953 : Prop := ∀ (L κ B₀ A₁ A₂ ι 𝒜 τ : Type) (ρ : 𝒜 → Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype B₀] [Fintype A₁]
  [Fintype A₂] [Finite ι] [Fintype 𝒜] [Fintype τ] [∀ a, Fintype (ρ a)] (n g e : ℕ) D (w : B₀ ⊕ κ → L) (S : Fin (n + 1) → B₀ ⊕ κ)
  (π₁ : A₁ → MvPolynomial B₀ ℚ) (π₂ : A₂ → MvPolynomial (B₀ ⊕ κ) ℚ) (F : Option ι → MvPolynomial ((B₀ ⊕ κ) ⊕ A₁ ⊕ A₂) ℤ)
  (p : ∀ a, ρ a → A₂) (q : A₂) (s : 𝒜 → τ → MvPolynomial (B₀ ⊕ κ) ℤ) (b : B₀ → v641076), Module.finrank ℚ v641076 + w901613.w360195 v641076 ≤ v139598.ω → w963519 ℚ D (w ∘ S) → B.w889322 g (w ∘ S) w →
  card A₁ + card A₂ + e + ∑ a, (card (ρ a) + card τ) ≤ g → 0 < e → (∀ a, (π₁ a).totalDegree ≤ g) → (∀ a, (π₂ a).totalDegree ≤ g) →
  (∀ a, v992012 g (F a)) → (∀ a i, v992012 g (s a i)) →
  (∀ a, aeval (Sum.elim w (Sum.elim (fun a => aeval (w ∘ .inl) (π₁ a)) fun a => aeval w (π₂ a))) (F a) = 0 ↔ a ≠ none) → aeval w (π₂ q) ≠ 0 →
  (∀ a i, w799124 D (aeval w (π₂ (p a i)) / aeval w (π₂ q)) e (w874281 · fun k => aeval w (s a k))) →
  ∃ (c : A₁ → w687479) (φ : (κ → v641076) → A₂ → w687479), ∀ (x : κ → v641076) (u : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → w687479),
    u = Sum.elim (fun l => ((Sum.elim b x l : v641076) : w687479)) (Sum.elim c (φ x)) → w440010 w (u ∘ .inl) → (∀ a, aeval u (F (some a)) = 0) ∧
      ∀ H : ℝ, 1 ≤ H → ¬ w536890 (W (T 9 g)) (Sum.elim b x ∘ S) → (∀ l, v818239 ![1, u (.inl l)] ≤ H) → aeval u (F none) ≠ 0 ∧ ∀ a,
        (∀ O : ValuationSubring v641076, (∀ l, b l ∈ O) → ∃ ξ : MvPolynomial (B₀ ⊕ κ) ℤ,
          w874281 O (fun k => aeval (Sum.elim b x) (s a k)) = O.valuation (aeval (Sum.elim b x) ξ) ^ e) →
        e * v818239 (φ x ∘ p a) ≤ v818239 (fun k => aeval (u ∘ .inl) (s a k)) + e * ((card B₀ + 1) * H + (W (T 9 g) : ℕ) * v139598.ω)
def w773204 : Prop := w461908 → w802107 → w697402 → w851953 → w645496

end
end w438756.P
