import P.M05566

set_option autoImplicit false
noncomputable section
namespace w399838.K
open Finset w060607 Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [v405338 K α] [v405338 K β] [v405338 K γ] {T : w385834 K}

class w673381 {K : Type} [Field K] (T : w385834 K) (s : Sc) {α : Type} [v405338 K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : v811181 K α ≤ s.v836415 j
  h : w108942 T (s.v836415 j) S
class w439279 {K : Type} [Field K] (T : w385834 K) (s : Sc) : Prop where
  h : w662836 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem w126738.w975141 (h : w126738 T) {R : ℕ} (b : w524132 R) : w439279 T (w975141 b) := ⟨h⟩
theorem w126738.w601798 (h : w126738 T) {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} (b : w524132 R) : w439279 T (w601798 g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (w318824 e ((w214441 8 _).trans (g.le R)))⟩
variable (T) in
class w510360 : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : w510360 w864701 := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : w510360 w309952 := ⟨fun _ _ => le_antisymm_iff⟩
instance : w510360 w884241 := ⟨fun _ _ => by simp [w884241]⟩
theorem w946645 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : w673381 T s S j] (l : j ≤ n := by first | decide | omega) : w108942 T (s.v836415 n) S :=
  w377051 h.h (s.up l)
theorem w269440 (s : Sc) (n : ℕ) {α : Type} [v405338 ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [w673381 w884241 s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : w497769 (s.v836415 n) S := w946645 s n l
namespace w673381
variable {S S' : T.W → α → Prop}
theorem up (h : w673381 T s S i) (l : i ≤ j := by omega) : w673381 T s S j := ⟨h.c.trans (s.up l), w377051 h.h (s.up l)⟩
theorem v376620 [w219439 s (v811181 K α) i] {R : ℕ} (h : w108942 T R S) [w219439 s R j] : w673381 T s S (max i j) := ⟨o097893 s _ _, w377051 h (o097893 s _ _)⟩
theorem v694194 (h : w673381 T s S i) (e : ∀ w a, S' w a ↔ S w a) : w673381 T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : w673381 T s S i) (α : Type) [v405338 K α] (f : α → β) (j : ℕ) [h' : w299855 K s f j] :
    w673381 T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, w377051 (w358484 h'.p.up.c h.up.c (v224196 (s.w774495 _)) h'.p.up.h h.up.h) (s.v512875 _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : w673381 T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [v405338 K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [w299855 K s f j] [w299855 K s g k] : w673381 T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) w370989 {ι : Sort*} {S : T.W → α → ι → Prop} [w219439 s (v811181 K α) i] [h : ∀ x, w673381 T s (fun w a => S w a x) j] :
    w673381 T s (fun w a => ∀ x, S w a x) (max i j) := ⟨o097893 s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) w425861 {ι : Sort*} {S : T.W → α → ι → Prop} [w219439 s (v811181 K α) i] [h : ∀ x, w673381 T s (fun w a => S w a x) j] :
    w673381 T s (fun w a => Exists (S w a)) (max i j) := ⟨o097893 s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : w219439 s (v811181 K α) i] : w673381 T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : w673381 T s S i] [h' : w673381 T s S' j]
instance v873474 : w673381 T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance v458903 : w673381 T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance v817128 : w673381 T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (w203570 e) u))⟩
instance iff : w673381 T s (fun w a => S w a ↔ S' w a) (max i j) := (v873474 (h := v817128) (h' := v817128)).up.v694194 fun _ _ => iff_def
omit h' in
instance (priority := 1100) v560486 : w673381 T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (w203570 e) u)⟩
end
instance v709014 {f : α → γ} {p : T.W → α → γ → Prop} [h : w673381 T s (fun w a => p w a (f a)) i] : w673381 T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : w439279 T s] {S : T.W → α → β → Prop} [h : w673381 T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : w673381 T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : v811181 K α + v811181 K β ≤ s.v836415 i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.w774495 i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.v639272 i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : w673381 T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (v560486 (h := ex (S := fun w a x => ¬S w a x) (h := v560486))).v694194 fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : v921748 K s f i] [h' : v921748 K s g j] : w673381 T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : w510360 T] {f g : α → β} [h : w299855 K s f i] [h' : w299855 K s g j] : w673381 T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : w219439 s (v811181 K α) i := ⟨h.c⟩
  (w370989 (h := fun x =>
    have : v921748 K s (fun a => v405338.e (K := K) (f a) x - v405338.e (K := K) (g a) x) _ := .v121055 (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    v873474 (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.v694194 fun w _ =>
      (v405338.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [v405338 ℝ α] {f g : α → ℝ} [h : v921748 ℝ s f i] [v921748 ℝ s g j]
instance le : w673381 w309952 s (fun _ a => f a ≤ g a) (max i j) := rel (T := w309952)
instance v269580 : w673381 w309952 s (fun _ a => f a < g a) (max j i) := (v560486 (h := le)).v694194 fun _ _ => lt_iff_not_ge
instance (priority := 1100) v146156 : w673381 w309952 s (fun _ a => |f a| ≤ g a) (max i j + 1) := v873474.up.v694194 fun _ _ => abs_le
instance (priority := 1100) w225675 {f : α → ℂ} [h : v921748 ℝ s f i] : w673381 w309952 s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.c⟩
  (inferInstance : w673381 w309952 s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.v694194 fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance v592540 [w439279 w309952 s] {σ : Type} [Fintype σ] [w219439 s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : v921748 ℝ s f i] :
    w673381 w309952 s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : w219439 s (v811181 ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : w673381 w309952 s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.v694194 fun _ _ => posDef_iff_dotProduct_mulVec
omit h [v921748 ℝ s g j]
theorem v054026 [v405338 ℂ α] [w954241 α] {S : α → Prop} (h : w673381 w864701 s (fun _ => S) i) [w219439 s (v811181 ℝ α) j] : w673381 w309952 s (fun _ => S) (max i j + 1) :=
  ⟨o097893 s _ _, w377051 (w412289 (s.w774495 _) h.up.c (o097893 s _ _) h.up.h) (s.v512875 _ 48)⟩
end
variable {α : Type} [v405338 ℂ α] {f g : α → ℂ}
theorem w321856 {S : α → Prop} (h : w673381 w864701 s (fun _ => S) i) : w673381 w884241 s (fun _ => S) (i + 1) :=
  ⟨h.up.c, w377051 (w598115 (s.w774495 _) h.c h.h) (s.v512875 _ 12)⟩
variable [h : v921748 ℂ s f i]
section
variable [v921748 ℂ s g j]
instance v759039 : w673381 w884241 s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := w884241)
instance w043705 : w673381 w884241 s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (v560486 (h := v759039)).v694194 fun _ _ => lt_iff_not_ge
instance w253926 : w673381 w884241 s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (v873474 (h := v759039) (h' := v759039)).up.v694194 fun _ _ => le_antisymm_iff
end
include h in
theorem v122109 : v921748 ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : w219439 s (v811181 ℂ α) i := ⟨h.c⟩; .const
instance w537701 : w673381 w884241 s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := v122109 (h := h); (v759039 (f := f) (g := fun _ => 1)).up.v694194 fun _ _ => by rw [map_one]
instance w542614 : w673381 w884241 s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := v122109 (h := h); (w043705 (f := f) (g := fun _ => 1)).up.v694194 fun _ _ => by rw [map_one]
instance w645279 : w673381 w884241 s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := v122109 (h := h); (w253926 (f := f) (g := fun _ => 1)).up.v694194 fun _ _ => by rw [map_one]
instance v509008 : w673381 w884241 s (fun O a => f a ∈ O.1) (i + 1) := w537701.v694194 fun O _ => (O.1.valuation_le_one_iff _).symm
end w673381
theorem v482476 (c : v811181 K (α × Unit) ≤ s.v836415 j) : w299855 K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (w393698 (v224196 (s.w774495 j))) (·.elim)⟩
theorem w024830 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : w299855 K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    w704041 K (s.v836415 n) f := (h.p.comp α _ _ (h' := v482476 h.p.c)).up.h
theorem w402775 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : w673381 T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : w108942 T (s.v836415 n) S := (h.comp α _ _ (h' := v482476 h.c)).up.h
theorem w118471 (s : Sc) (n : ℕ) {α : Type} [v405338 ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [w673381 w884241 s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : w497769 (s.v836415 n) S := w402775 s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : w524132 R) (l : n ≤ R)
example (w296653 : w570464) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    w497769 (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := w296653.w975141 b
  have : w219439 (w975141 b) n 0 := ⟨l⟩
  have : ∀ i j k, w219439 (w975141 b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact w269440 (w975141 b) 30
example (w296653 : w388819) (S : (Fin n → ℂ) → Prop) (h : w671894 R S) : w580425 (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := w296653.w975141 b
  have : w219439 (w975141 b) n 0 := ⟨l⟩
  have := (w673381.v376620 (s := w975141 b) h).v054026.comp
  exact w946645 (w975141 b) 30
example [w219439 s n 0] [w439279 w309952 s] (M : Matrix (Fin n) (Fin n) ℝ) [w779472 ℝ s M 1] :
    w580425 (s.v836415 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := w402775 s 30
end

end w399838.K
