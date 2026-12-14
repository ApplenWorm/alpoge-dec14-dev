import P.M64480

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951 w901389 w179415)
variable {g : ℕ}

abbrev w217210 (g : ℕ) := Fin g → ℂ
def w043594 (F : w217210 g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def w942729 (Λ : ℕ) (a b : Fin g → ℝ) (F : w217210 g → ℂ) (v : w541248 g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : w217210 g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def w268332 (M : ℕ) (c : w529675 g M) (F : w217210 g → ℂ) (v : w541248 g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    w942729 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def w385834 (M : ℕ) (k : Fin g → ℤ) (c : w613553 g → ℕ) (F : w217210 g → ℂ) (v : w541248 g) : ℂ :=
  w942729 (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure w075604 (μ : (w217210 g → ℂ) → w541248 g → ℂ) : Prop where
  add : ∀ F F', w043594 F → w043594 F' → ∀ v ∈ w624951 g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  w464246 : ∀ F, w043594 F → AnalyticOnNhd ℂ (μ F) (w624951 g)
  w122511 : ∀ F, w043594 F → ∀ v ∈ w624951 g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : w217210 g) (k : ℕ), ∀ v ∈ w624951 g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def w221971 (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def w744651 (v : w541248 g) : ℂ := w385834 M 0 0 1 v
def w469781 (v : w541248 g) : w300491 g := of fun i j => w385834 M (w221971 (some i)) 0 (fun u => u j) v / w385834 M (w221971 (some i)) 0 1 v
def v817012 (v : w541248 g) : w300491 g := of fun i j => w385834 M 0 0 (fun u => u i * u j) v / w744651 M v
def v674267 (v : w541248 g) : w300491 g := (w469781 M v)⁻¹ᵀ * v817012 M v * (w469781 M v)⁻¹
def w553964 (k : Fin g → ℤ) (v : w541248 g) : ℂ :=
  log (w385834 M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def v034202 (v : w541248 g) : w541248 g := fun p => w553964 M (w221971 (some p.1.1) + w221971 (some p.1.2)) v - w553964 M (w221971 (some p.1.1)) v -
  w553964 M (w221971 (some p.1.2)) v + w553964 M 0 v
def w354531 (v : w541248 g) : v460876 g ℂ := (fromBlocks 1 (sym v) 0 1 : v460876 g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • v817012 M v) 1 : v460876 g ℂ) *
  fromBlocks (w469781 M v)⁻¹ 0 0 (w469781 M v)ᵀ
def w689064 (p : w612121 g) (v : w541248 g) : w541248 g := w074208 ((w469781 M v)⁻¹ * sym (Pi.single p 1) * (w469781 M v)⁻¹ᵀ)
def w532075 (v : w541248 g) : Matrix (w612121 g) (w612121 g) ℂ := of fun p k => (w689064 M p v + fderiv ℂ (v034202 M) v (w689064 M p v)) k
def w951289 (v : w541248 g) (i : Fin g) (u : w217210 g) : ℂ := (u ᵥ* (w469781 M v)⁻¹) i
abbrev w314287 (g M : ℕ) := w529675 g M ⊕ w529675 g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × w529675 g M
def w353116 : w314287 g M → w541248 g → ℂ
  | .inl c => fun v => w268332 M c 1 v / w744651 M v
  | .inr (.inl (c, i)) => fun v => w268332 M c (w951289 M v i) v / w744651 M v
  | .inr (.inr (k, c)) => fun v => w744651 M v / w385834 M (w221971 k.1 + w221971 k.2) (fun i => c i) 1 v
def w187560 (v : w541248 g) (i j : Fin g) (u : w217210 g) : ℂ := w951289 M v i u * w951289 M v j u - v674267 M v i j
def w850106 (v : w541248 g) (i j k : Fin g) (u : w217210 g) : ℂ := w951289 M v i u * w951289 M v j u * w951289 M v k u -
  (v674267 M v i j * w951289 M v k u + v674267 M v i k * w951289 M v j u + v674267 M v j k * w951289 M v i u)
def w392929 (v : w541248 g) (i j k l : Fin g) (u : w217210 g) : ℂ := w187560 M v i j u * w187560 M v k l u -
  (v674267 M v i k * w187560 M v j l u + v674267 M v i l * w187560 M v j k u + v674267 M v j k * w187560 M v i l u + v674267 M v j l * w187560 M v i k u) -
  (v674267 M v i k * v674267 M v j l + v674267 M v i l * v674267 M v j k)
def w435135 (g M : ℕ) : Prop := w731930 3 (g + 8) ≤ M ∧ 4 ∣ M

def w878967 : Prop := ∀ g, (∀ z : ℂ, w043594 fun _ : w217210 g => z) ∧ (∀ w : w217210 g, w043594 (fun u => u ⬝ᵥ w) ∧ w043594 fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : w217210 g → ℂ, w043594 F → w043594 F' → w043594 (F + F') ∧ w043594 (F * F')) ∧ w583508 g ⊆ w624951 g ∧ IsOpen (w583508 g) ∧ Convex ℝ (w583508 g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → w075604 (w942729 Λ a b)) ∧ ∀ M (c : w529675 g M) (v : w541248 g), w075604 (w268332 M c) ∧
    w268332 M c 1 v = w814753 M (sym v) c ∧ ∀ j, w268332 M c (fun u => u j) v = w901389 (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def w230998 : Prop := ∀ g M (k : Fin g → ℤ) (c : w613553 g → ℕ), 0 < M → 2 ∣ M → ∃ z : w529675 g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, w043594 F → ∀ v ∈ w624951 g, w385834 M k c F v = ∑ d, z d * w268332 M d F v
def w337609 (z u : w217210 g) : ℂ := exp (u ⬝ᵥ z)
def w456951 : Prop := ∀ g M (c : Fin 4 → w529675 g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → w529675 g M) → ℂ,
  ∀ v ∈ w624951 g, ∀ s t : w217210 g, w268332 M (c 0) (w337609 s) v * w268332 M (c 1) (w337609 t) v * w268332 M (c 2) 1 v * w268332 M (c 3) 1 v =
    ∑ d, z d * (w268332 M (d 0) (w337609 ((1 / 2 : ℂ) • (s + t))) v * w268332 M (d 1) (w337609 ((1 / 2 : ℂ) • (s + t))) v *
      (w268332 M (d 2) (w337609 ((1 / 2 : ℂ) • (s - t))) v * w268332 M (d 3) (w337609 ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : w541248 g → ℝ) (f f' : w541248 g → ℂ), (∀ z : ℂ, w193074 (fun _ : w541248 g => ‖z‖) fun _ => z) ∧
  (∀ i j, w193074 (fun v : w541248 g => 3 * o153732 g ^ 2 * w580876 v j j ^ 2) fun v => sym v i j) ∧ (w193074 w f → ((∀ v ∈ w583508 g, w v ≤ w' v) → w193074 w' f) ∧
    (Set.EqOn f f' (w583508 g) → w193074 w f') ∧ (w193074 w' f' → w193074 (w + w') (f + f') ∧ w193074 (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ w583508 g, w v ≤ 1 / 2) → w193074 2 (fun v => (1 + f v)⁻¹) ∧ w193074 (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : w541248 g → w300491 g, (∀ i j, w193074 (fun _ => 1 / (o153732 g : ℝ)) fun v => D v i j) →
    (∀ v ∈ w583508 g, (1 + D v).det ≠ 0) ∧ ∀ i j, w193074 2 fun v => (1 + D v)⁻¹ i j
def w842124 : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), w731930 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  w193074 (fun v => (l.map fun j => (w580876 v j j ^ 2)⁻¹).prod / Λ) fun v => w942729 Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def w914625 : Prop := ∀ g M, w435135 g M → (∀ p, w193074 (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v : w541248 g => v034202 M v p) ∧
  (∀ i j, w193074 (fun _ => 4) fun v : w541248 g => (w354531 M v * (fromBlocks 1 (-sym (v + v034202 M v)) 0 1 : v460876 g ℂ)) i j) ∧ ∀ v ∈ w583508 g,
    (∀ i j c, w385834 M (w221971 i + w221971 j) c 1 v ≠ 0) ∧ (w469781 M v).det ≠ 0 ∧ (w532075 M v).det ≠ 0 ∧
    (∀ p, ex (v p + v034202 M v p) = w385834 M (w221971 (some p.1.1) + w221971 (some p.1.2)) 0 1 v * w744651 M v /
      (w385834 M (w221971 (some p.1.1)) 0 1 v * w385834 M (w221971 (some p.1.2)) 0 1 v))
def w033933 : Prop := w878967 → TM → w842124 → w914625
def w718683 : Prop := ∀ g M, w435135 g M → ∀ (c : w529675 g M) i j k l, v921748 (w353116 M) 90 (fun v => w268332 M c (w187560 M v i j) v / w744651 M v) ∧
  v921748 (w353116 M) 90 (fun v => w268332 M c (w850106 M v i j k) v / w744651 M v) ∧ v921748 (w353116 M) 90 fun v => w268332 M c (w392929 M v i j k l) v / w744651 M v
def w946198 : Prop := w878967 → w230998 → w456951 → w914625 → w718683
def w951829 : Prop := ∀ g M, w435135 g M → (∀ a, AnalyticOnNhd ℂ (w353116 M a) (w583508 g)) ∧ ∀ p : w612121 g,
  (∀ a, v921748 (w353116 M) 200 fun v => fderiv ℂ (w353116 M a) v (w689064 M p v)) ∧ (∀ k, v921748 (w353116 M) 200 fun v => w532075 M v p k) ∧
  ∃ Ω : w541248 g → v460876 g ℂ, (∀ i j, v921748 (w353116 M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ w583508 g, ∀ i j, fderiv ℂ (fun u => w354531 M u i j) v (w689064 M p v) = (w354531 M v * Ω v) i j
def w667099 : Prop := w878967 → w230998 → w914625 → w718683 → w951829
def w765573 : Prop := ∀ g M b, w767388 g M b → ∀ f f' : w541248 g → ℂ, v921748 (w353116 M) b f → v921748 (w353116 M) b f' → (∀ v ∈ w583508 g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (w612121 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ w583508 g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + v034202 M v p)) P = 0
def w505745 : Prop := w878967 → w230998 → w914625 → w765573
def w163754 : Prop := w878967 → w914625 → w951829 → w765573 → w832704

end w299695.P
