module

public import P.M72641
public import P.M50631

@[expose] public section

namespace w357961.v810778.v518328
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev w468266 (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev w812906 (R : Type) := Bool ⊕ Bool × Option R
abbrev w253276 (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev w809348 (R : Type) (τ w : ℕ) := (Bool ⊕ w253276 R τ) ⊕ Fin w
abbrev w435135 (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev w632775 (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × w468266 R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (w468266 R w ⊕ Bool × L → F) → w654877)

def v983668 (u : Bool × Fin 3 × Fin k → F) (b i) := w733006 fun j => u (b, i, j)
def w246440 (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (v777704 (v983668 u false 0 < e)) fun p => v777704 (cond p.2 (v983668 u false 1 < v983668 u p.1 2) (v983668 u p.1 2 < v983668 u false 1)))
def w972127 (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def w238639 (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × w468266 R w → F)
    (g : Option (Bool × Bool) → F) : w812906 R → w809348 R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (v777704 b)) (Sum.elim (v777704 <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (v777704 <| some p = ·) (w972127 e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def w562050 (g g' : F) (m : w468266 R w → F) (x : Bool × L → F) : w654877 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else v777704 (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def w309818 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : w812906 R × w809348 R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × w468266 R w → F) : Prop :=
  (∀ p, y p = w238639 e₁ e₂ e₃ c u m (w246440 e u) p.1 p.2) ∧ w527648 e (v983668 u true) (v983668 u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def v272779 (e : ℕ) (x : w435135 τ L ⊕ w812906 R × w809348 R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × w468266 R w → F) : w654877 :=
  v777704 (w309818 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, w562050 A (w246440 e u (s, true)) (w246440 e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def w982008 (e : ℕ) (x : w435135 τ L ⊕ w812906 R × w809348 R τ w → F) : w654877 := ∑ u, ∑ v, ∑ m, v272779 e₁ e₂ e₃ A e x u v m

lemma w388522 {ι : Type} [Nonempty ι] (hA : ∀ b, w516496 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → w468266 R w → F}
    {x : (ι → F) → Bool × L → F} (hg : w843220 g) (hg' : w843220 g') (hm : ∀ j, w843220 (m · j)) (hx : ∀ j, w843220 (x · j)) :
    w516496 (10 * s + 10 * (10 * s + 10 * (card (w468266 R w) + card L))) fun z => w562050 A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, w516496 s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact w242364 hg (host _) (w242364 hg' (host _) (w782360 (w174327 hm fun _ => .const 0)
    (w174327 (fun i => hx (false, i)) fun i => hx (true, i))))

lemma w760779 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    w523590 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => w246440 e fun p => x (r p) := by
  let _ := Val.v509967
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, w843220 (a · i)) → (∀ i, w843220 (b · i)) →
      w516496 (5 * k + 1) fun x => v777704 (x o = v777704 (w733006 (a x) < w733006 (b x))) := fun o a b =>
    w987486 (w285766.w452360 k a b (.const 0) (.v910903 o)) fun x => by simp [w381184]
  have w573261 : ∀ b i j, w843220 fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .v910903 _
  refine w987486 (w624417 ?_) fun x => w279204 funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [w987486 (lt (b := fun _ => w687516 k e) _ (w573261 false 0) fun _ => .const _) fun x => by rw [w042790 he]; rfl,
    lt _ (w573261 s 2) (w573261 false 1), lt _ (w573261 false 1) (w573261 s 2)]

lemma w951337 {ι : Type} (rc : Option (Bool × Fin τ) → ι) (w484899 : Bool × Fin 3 × Fin k → ι) (w517237 : Bool × w468266 R w → ι)
    (w510753 : Option (Bool × Bool) → ι) (o : ι) (p : w812906 R × w809348 R τ w) : w516496 128 fun x : ι → F => v777704 (x o =
      w238639 e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (w484899 i)) (fun i => x (w517237 i)) (fun i => x (w510753 i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : w843220 fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, w843220 f → w516496 128 fun x => v777704 (x o = f x) := fun h =>
    w817915 (.v910903 o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.v910903 _)
  · exact v (.const _)
  · exact v (.v910903 _)
  · exact v (w046022 e₂ (fun p => w484899 (b, p)) i)
  · exact v (.v910903 _)
  · exact w817915 (.v910903 _) (.v910903 _) (.v910903 _) (by cases t; exacts [.const _, .v910903 _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact w817915 (.v910903 _) (.v910903 _) (w046022 e₁ (fun q => w484899 (false, cond q.1 1 0, q.2)) i)
      (w046022 e₁ (fun q => w484899 (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [w046022 e₃ (fun j => w517237 (s, .inl j)) i, .v910903 _])

lemma w189274 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (w484899 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → w654877, w516496 (200 * k + 100) Φ ∧ ∀ x, x g = v777704 (v983668 (fun i => x (w484899 i)) false 0 < e) →
      Φ x = v777704 (w527648 e (v983668 (fun i => x (w484899 i)) true) (v983668 (fun i => x (w484899 i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : w843220 fun _ : ι → F => (0 : F) := .const _
  have w573261 : ∀ b i j, w843220 fun x : ι → F => x (w484899 (b, i, j)) := fun _ _ _ => .v910903 _
  refine ⟨_, w550935 ((w174327 (w573261 false 0) (w573261 true 0)).mul (w242364 (.v910903 g)
    (w782360 (w195602 k (w573261 true 1) (fun _ => c0) (w573261 false 1) (.const 1))
      (w195602 k (w573261 false 2) (fun _ => c0) (w573261 true 2) (.const 1)))
    (w782360 (w174327 (w573261 false 0) fun i => .const (w687516 k e i))
      (w782360 (w174327 (w573261 false 1) fun _ => c0) (w174327 (w573261 true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : w733006 (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.w410035]
  rw [w591477, w123454, hx]
  refine w279204 ?_
  simp only [← w323031.eq_iff, z, w042790 he, w527648, v983668, w831236, ZMod.val_one]
  omega

lemma w793335 (hA : ∀ b, w516496 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    w516496 (1000 * (s + card (w812906 R × w809348 R τ w) + card (w632775 R k w L) + 1)) (w982008 e₁ e₂ e₃ A e) := by
  let ι := (w435135 τ L ⊕ w812906 R × w809348 R τ w) ⊕ w632775 R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let w484899 : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := w189274 he w484899 (.inr none)
  have slots := w624417 fun p => w951337 e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) w484899
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := w624417 fun p : Fin 3 × Fin k => w722664 (ι := κ) (.v910903 (.inl (.inl (.inl (.inl none)))))
    (.v910903 (w484899 (true, p))) (.v910903 (w484899 (false, p))) fun a b c => a ≠ 1 → b = c
  have w652370 := w613196 fun s : Bool => w388522 A (ι := κ) hA (.v910903 (.inr (some (s, true))))
    (.v910903 (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .v910903 _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .v910903 _
  refine w550935 (w987486 (w481191 ((w760779 he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul w652370))) fun x => ?_) (by simp; omega)
  simp only [w968454, w982008, v272779]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, w484899, w123454, w309818, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma w124771 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    w988864 i (i + 1) (w562050 A g g' m x) ∧ w225675 D (w562050 A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold w562050
  split_ifs
  exacts [hA .., hA .., ⟨(w849728.v777704 _).f670928, (w345654 _).trans (one_le_pow₀ one_le_two)⟩]

lemma w153394 {B : Type} [Fintype B] {f : (B → F) → w654877} {n : ℕ} (h : ∀ b, w225675 D (f b) ≤ 2 ^ n) :
    w225675 D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (w645316 _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma w536514 {B : Type} [Fintype B] {f : B → w654877} {n : ℕ} (h : ∀ b, w225675 D (f b) ≤ 2 ^ n) :
    w225675 D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (w493967 _ _).trans ((prod_le_prod₀ (fun _ _ => w603083 _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma w406323 {p : Prop} {a : w654877} : w225675 D (v777704 p * a) ≤ w225675 D a :=
  w162205.trans (mul_le_of_le_one_left (w603083 _ _) (w345654 _))

lemma w237489 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    w988864 i (i + 1) (w982008 e₁ e₂ e₃ A e x) ∧ w225675 D (w982008 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (w632775 R k w L) + 4 * s) := by
  refine ⟨.v078602 fun _ _ => .v078602 fun _ _ => .v078602 fun _ _ => (w849728.v777704 _).f670928.mul
    (.v227210 fun _ _ => (w124771 A hA ..).1), ?_⟩
  refine (w153394 fun _ => w153394 fun _ => w153394 fun _ =>
    w406323.trans (w536514 fun _ => (w124771 A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end w357961.v810778.v518328
