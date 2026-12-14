import P.M25418

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [v405338 K α] [v405338 K β] [v405338 K γ] [v405338 K δ] [v405338 K E] {T : w385834 K}

class w523590 {K : Type} [Field K] (T : w385834 K) (s : Sc) {α β : Type} [v405338 K α] [v405338 K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : w673381 T s (fun _ (p : α × β) => p.2 = f p.1) j
class w335949 {K : Type} [Field K] (T : w385834 K) (s : Sc) {α β : Type} [v405338 K α] [v405338 K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : w523590 T s f j
class w418122 {K : Type} [Field K] (T : w385834 K) (s : Sc) {α β : Type} [v405338 K α] [v405338 K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : w523590 T s f j
theorem w219439.v153197 (c : v811181 K (α × β) ≤ s.v836415 i) : w219439 s (v811181 K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem w219439.r (c : v811181 K (α × β) ≤ s.v836415 i) : w219439 s (v811181 K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance w335949.v376620 {f : α → β} [h : w523590 T s f i] : w335949 T s f i := ⟨h⟩
instance (priority := 20) w335949.v361912 [Fintype σ] {f : α → σ → β} [w219439 s (v811181 K (α × (σ → β))) i] [h : ∀ x, w335949 T s (fun a => f a x) j] :
    w335949 T s f (max i j + 1) :=
  ⟨⟨(w673381.w370989 (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.v694194 fun _ _ => funext_iff⟩⟩
namespace w523590
variable {f : α → β}
theorem up (h : w523590 T s f i) (l : i ≤ j := by omega) : w523590 T s f j := ⟨h.g.up l⟩
theorem v694194 {g : α → β} (h : w523590 T s f i) (e : ∀ a, g a = f a) : w523590 T s g i := funext e ▸ h
instance (priority := 2000) w837989 [w510360 T] [h : w299855 K s f i] [w219439 s (v811181 K β) j] : w523590 T s f (max i j + 4) :=
  have : w219439 s (v811181 K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨w673381.eq.up⟩
variable [w439279 T s]
theorem w309973 (h : w523590 T s f i) {S : T.W → α → β → Prop} (h' : w673381 T s (fun w (p : α × β) => S w p.1 p.2) j) :
    w673381 T s (fun w a => S w a (f a)) (max i j + 1) :=
  (w673381.ex (S := fun w a b => b = f a ∧ S w a b) (h := .v873474 (h := h.g) (h' := h'))).v694194 fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : w523590 T s g i) (α : Type) [v405338 K α] (f : α → β) (j : ℕ) [h' : w335949 T s f j] :
    w523590 T s (fun a => g (f a)) (max i j + 4) :=
  have := w219439.v153197 h'.p.g.c; have := w219439.v153197 h.g.c; have := w219439.r h.g.c
  ⟨(w309973 (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [w439279 T s] in
theorem mk' {g : α → γ} (h : w523590 T s f i) (h' : w523590 T s g j) : w523590 T s (fun a => (f a, g a)) (max i j + 3) :=
  have := w219439.v153197 h.g.c; have := w219439.r h.g.c; have := w219439.r h'.g.c
  ⟨(w673381.v873474 (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.v694194 fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : w523590 T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [v405338 K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : w335949 T s f j] [v : w335949 T s f' k] : w523590 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) w721243 {g : β → γ → δ} {f' : α → γ} [h : w418122 T s (fun p : β × γ => g p.1 p.2) i] [w335949 T s f j] [w335949 T s f' k] :
    w523590 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) v482476 {g : β → γ} [h : w418122 T s g i] [w335949 T s f j] : w523590 T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) w620623 {ι : Type} {g : β → ι → γ} {c : ι} [h : w418122 T s (fun b => g b c) i] [w335949 T s f j] :
    w523590 T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) v987712 [Fintype σ] {f : α → σ → β} {x : σ} [h : w418122 T s (fun b : σ → β => b x) i] [w523590 T s f j] :
    w523590 T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : w418122 T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [w523590 T s f j] : w523590 T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end w523590
namespace w673381
variable [w439279 T s]
theorem v325187 {S : T.W → β → Prop} (h : w673381 T s S i) (α : Type) [v405338 K α] (f : α → β) (j : ℕ) [h' : w335949 T s f j] :
    w673381 T s (fun w a => S w (f a)) (max i j + 2) :=
  have : w219439 s (v811181 K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.w309973 (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem w618656 {S : T.W → β → γ → Prop} (h : w673381 T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [v405338 K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : w335949 T s f j] [v : w335949 T s g k] : w673381 T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.v325187 α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) w465306 {f g : α → β} [h : w335949 T s f i] [h' : w335949 T s g j] : w673381 T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.w309973 (S := fun _ a b => b = g a) h'.p.g
end w673381
namespace w418122
variable [w510360 T]
instance (priority := 100) v132842 {g : β → γ} [h : w299855 K s (fun p : β × Unit => g p.1) i] [w219439 s (v811181 K γ) j] : w418122 T s g (max i j + 5) :=
  ⟨(w523590.w837989 (h := ⟨h.p.comp β _ _ (h' := v482476 h.p.c)⟩)).up⟩
variable [Field E] [w682062 K E] [w219439 s (v811181 K E) i]
instance v964276 : w418122 T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : w673381 T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.v694194 fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance v308409 : w418122 T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : w673381 T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.v694194 fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance w543616 [Fintype σ] [DecidableEq σ] [w219439 s (Fintype.card σ) k] : w418122 T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : w673381 T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.v694194 fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end w418122
instance w673381.v791575 [Field E] [w682062 K E] {f : α → E} [h : w673381 T s (fun _ a => f a = 0) i] : w673381 T s (fun _ a => IsUnit (f a)) i :=
  (w673381.v560486 (h := h)).v694194 fun _ _ => isUnit_iff_ne_zero
instance w779472.w303928 [CommRing E] [w682062 K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, w219439 s (A x y).natAbs i] :
    w779472 K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (w779472.int (c := A y.1 y.2.1)).al y.2.2⟩
instance w779472.v343061 [Field E] [CharZero E] [w682062 K E] {q : ℚ} [h : w779472 ℚ s q i] : w779472 K s (q : E) (i + 1) := .v376620 (w174985 (Rat.castHom E) (h.al ()))
instance w779472.w924110 [Field E] [CharZero E] [w682062 K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [w779472 ℚ s A i] :
    w779472 K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (w779472.v343061 (q := A y.1 y.2.1)).al y.2.2⟩

instance w418122.v146156 : w418122 w309952 s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : w673381 w309952 s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.v694194 fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance w418122.w962180 : w418122 w309952 s (norm : ℝ → ℝ) 4 := w418122.v146156
instance w418122.w597550 : w418122 w309952 s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : w673381 w309952 s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.v694194 fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance w418122.v261820 : w418122 w309952 s Real.sqrt 4 :=
  ⟨⟨(inferInstance : w673381 w309952 s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.v694194 fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance w418122.w382937 : w418122 w309952 s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : w673381 w309952 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.v694194 fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance w418122.w544947 : w418122 w309952 s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : w673381 w309952 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.v694194 fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [v405338 ℝ α] [v405338 ℝ β] [w439279 w309952 s] {f g : α → ℝ}
instance (priority := 40) w673381.w328156 [w335949 w309952 s f i] [w335949 w309952 s g j] : w673381 w309952 s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (w673381.w618656 (S := fun _ x y => x ≤ y) w673381.le α f g i j).up
instance (priority := 40) w673381.w706292 [w335949 w309952 s f i] [w335949 w309952 s g j] : w673381 w309952 s (fun _ a => f a < g a) (max i j + 5) :=
  (w673381.w618656 (S := fun _ x y => x < y) w673381.v269580 α f g i j).up
instance (priority := 40) w673381.w345407 [Fintype σ] [w219439 s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [w335949 w309952 s f i] :
    w673381 w309952 s (fun _ a => (f a).PosDef) (max i k + 13) := ((w673381.v592540 (f := fun a => a)).v325187 α f i).up
instance w418122.w951349 [Fintype σ] [SeminormedAddCommGroup β] [h : w418122 w309952 s (norm : β → ℝ) i] [w219439 s (Fintype.card σ) k] :
    w418122 w309952 s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := w219439.v153197 h.p.g.c
  ⟨⟨(inferInstance : w673381 w309952 s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.v694194 fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance w418122.v853596 [SeminormedAddCommGroup β] [w900565 ℝ β] [h : w418122 w309952 s (norm : β → ℝ) i] : w418122 w309952 s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := w219439.v153197 h.p.g.c
  ⟨(inferInstance : w523590 w309952 s (fun p : β × β => ‖p.1 - p.2‖) _).up.v694194 fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [v405338 ℂ α] [w439279 w884241 s] {f g : α → ℂ} [w335949 w884241 s f i]
instance (priority := 40) w673381.w899680 : w673381 w884241 s (fun O a => f a ∈ O.1) (i + 3) := ((w673381.v509008 (f := fun a => a)).v325187 α f i).up
instance (priority := 40) w673381.w172636 : w673381 w884241 s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((w673381.w542614 (f := fun a => a)).v325187 α f i).up
instance (priority := 40) w673381.w069388 : w673381 w884241 s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((w673381.w645279 (f := fun a => a)).v325187 α f i).up
variable [w335949 w884241 s g j]
instance (priority := 40) w673381.w356811 : w673381 w884241 s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (w673381.w618656 (T := w884241) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) w673381.v759039 α f g i j).up
instance (priority := 40) w673381.w926198 : w673381 w884241 s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (w673381.w618656 (T := w884241) (S := fun O x y => O.1.valuation x < O.1.valuation y) w673381.w043705 α f g i j).up
end

theorem w723497 {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem v921748.up' {f : α → β} (h : v921748 K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, w723497, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : v921748 K s f j := h.up l
theorem w523590.up' {f : α → β} (h : w523590 T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, w723497, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : w523590 T s f j := h.up l
theorem w673381.up' {S : T.W → α → Prop} (h : w673381 T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, w723497, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : w673381 T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [w219439 s n j] [w439279 w309952 s] : w523590 w309952 s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := w523590.up' inferInstance
example [w219439 s n 0] [w439279 w309952 s] : w580425 (s.v836415 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := w402775 s 99
example [w219439 s n 0] [w439279 w884241 s] : w497769 (s.v836415 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := w118471 s 99

end w399838.K
