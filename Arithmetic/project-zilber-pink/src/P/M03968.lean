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

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (w468266 R w ⊕ Bool × L → F) → w654877)

def v983668 (u : Bool × Fin 3 × Fin k → F) (b i) := w733006 fun j => u (b, i, j)
def w246440 (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (v777704 (v983668 u false 0 < e)) fun p => v777704 (cond p.2 (v983668 u false 1 < v983668 u p.1 2) (v983668 u p.1 2 <
    v983668 u false 1)))
def w972127 (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def w238639 (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × w468266 R w → F)
    (g : Option (Bool × Bool) → F) : w812906 R → w809348 R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (v777704 b)) (Sum.elim (v777704 <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (v777704 <| some p = ·) (w972127 e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def w562050 (g g' : F) (m : w468266 R w → F) (x : Bool × L → F) : w654877 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else v777704 (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def w309818 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : w812906 R × w809348 R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × w468266 R w → F) : Prop :=
  (∀ p, y p = w238639 e₁ e₂ e₃ c u m (w246440 e u) p.1 p.2) ∧ w527648 e (v983668 u true) (v983668 u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def v272779 (e : ℕ) (x : w435135 τ L ⊕ w812906 R × w809348 R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × w468266 R w → F) : w654877 :=
  v777704 (w309818 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, w562050 A (w246440 e u (s, true)) (w246440 e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def w982008 (e : ℕ) (x : w435135 τ L ⊕ w812906 R × w809348 R τ w → F) : w654877 := ∑ u, ∑ v, ∑ m, v272779 e₁ e₂ e₃ A e x u v m

lemma w388522 {ι : Type} [Nonempty ι] (hA : ∀ b, w516496 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → w468266
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : w843220 g) (hg' : w843220 g') (hm : ∀ j, w843220 (m · j)) (hx : ∀ j, w843220
      (x · j)) :
    w516496 (10 * s + 10 * (10 * s + 10 * (card (w468266 R w) + card L))) fun z => w562050 A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, w843220 fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact w987486 (w242364 hg ((hA true).comp hy) (w242364 hg' ((hA false).comp hy)
    (w782360 (w174327 (K := w468266 R w) hm fun _ => w843220.const 0)
      (w174327 (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma w760779 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    w523590 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => w246440 e fun p => x (r p) := by
  letI := Val.v509967
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, w843220 (a · i)) →
      (∀ i, w843220 (b · i)) → w516496 (5 * k + 1) fun x => v777704 (x (.inr o) = v777704 (w733006 (a x) < w733006 (b x))) :=
    fun o ha hb => w987486 (w285766.w452360 k ha hb (w843220.const 0) (w843220.v910903 (.inr o))) fun x =>
      w279204 <| w381184.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine w987486 (w624417 fun o => ?_) fun x => w279204 funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [w246440, v983668, cond, Option.elim]
  · simpa only [w042790 he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => w687516 k e) none (fun _ => w843220.v910903 _) fun _ => w843220.const _
  all_goals exact hc _ (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _

lemma w951337 {ι : Type} (rc : Option (Bool × Fin τ) → ι) (w484899 : Bool × Fin 3 × Fin k → ι) (w517237 :
    Bool × w468266 R w → ι)
    (w510753 : Option (Bool × Bool) → ι) (o : ι) (p : w812906 R × w809348 R τ w) : w516496 128 fun x : ι → F => v777704 (x
      o =
      w238639 e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (w484899 i)) (fun i => x (w517237 i)) (fun i => x (w510753 i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, w843220 f → w516496 128 fun x : ι → F => v777704 (x o = f x) := fun hf =>
    w817915 (w843220.v910903 o) hf (w843220.const 0) (w843220.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [w238639, w972127, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact w843220.v910903 _ | exact w843220.const _ | exact w046022 _ _ _)
    | exact w817915 (w843220.v910903 o) (w843220.v910903 _) (w843220.v910903 _) (by first | exact w843220.v910903 _ | exact w843220.const _)
        fun a b c e => a = (b + c) * e
    | exact w817915 (w843220.v910903 o) (w843220.v910903 _) (w046022 _ _ _) (w046022 _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma w189274 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (w484899 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → w654877, w516496 (200 * k + 100) Φ ∧ ∀ x, x g = v777704 (v983668 (fun i => x (w484899 i)) false 0 < e) →
      Φ x = v777704 (w527648 e (v983668 (fun i => x (w484899 i)) true) (v983668 (fun i => x (w484899 i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : w733006 (w687516 k 0) = 0 := w042790 (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, w843220 fun x : ι → F => x (w484899 (b, i, j)) := fun _ _ _ => w843220.v910903 _
  have c : ∀ n, ∀ j : Fin k, w843220 fun _ : ι → F => w687516 k n j := fun _ _ => w843220.const _
  refine ⟨_, w550935 ((w174327 (l false 0) (l true 0)).mul (w242364 (w843220.v910903 g)
    ((w195602 k (l true 1) (c 0) (l false 1) (w843220.const 1)).v873474
      (w195602 k (l false 2) (c 0) (l true 2) (w843220.const 1)))
    ((w174327 (l false 0) (c e)).v873474 ((w174327 (l false 1) (c 0)).v873474 (w174327 (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [w591477, w123454]
  refine w279204 ?_
  simp only [hx, w831236, w527648, v983668, ← w323031.eq_iff, w042790 he, h0, h1, add_zero]
  omega

lemma w793335 (hA : ∀ b, w516496 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    w516496 (1000 * (s + card (w812906 R × w809348 R τ w) + card (w632775 R k w L) + 1)) (w982008 e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, w573381⟩ := w189274 (ι := ((w435135 τ L ⊕ w812906 R × w809348 R τ w) ⊕ w632775 R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine w550935 (w987486 (w481191 (w523590.use (w760779 he fun p => .inr (.inl p)) (w516496.mul (w516496.mul
    (w516496.mul (w624417 fun q => w951337 e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (w624417 fun q : Fin 3 × Fin k =>
      w722664 (w843220.v910903 (.inl (.inl (.inl (.inl none))))) (w843220.v910903 (.inl (.inr (.inl (true, q)))))
        (w843220.v910903 (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (w613196 fun t => w388522 A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (w843220.v910903 (.inr (some (t, true)))) (w843220.v910903 (.inr (some (t, false)))) (fun _ => w843220.v910903 _)
      fun _ => w843220.v910903 _))))
    fun x => ?_) ?_
  · simp only [w982008, v272779, w968454, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [w573381]
    · simp only [w309818, w123454, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (w632775 R k w L) = 6 * k + card L + 2 * card (w468266 R w) := by
      simp only [w632775, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma w124771 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    w988864 i (i + 1) (w562050 A g g' m x) ∧ w225675 D (w562050 A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold w562050
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(w849728.v777704 _).f670928, (w345654 _).trans (one_le_pow₀ (by norm_num))⟩]

lemma w153394 {B : Type} [Fintype B] {f : (B → F) → w654877} {n : ℕ} (h : ∀ b, w225675 D (f b) ≤ 2 ^ n) :
    w225675 D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (w645316 _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma w536514 {B : Type} [Fintype B] {f : B → w654877} {n : ℕ} (h : ∀ b, w225675 D (f b) ≤ 2 ^ n) :
    w225675 D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (w493967 _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => w603083 _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma w406323 {p : Prop} {a : w654877} : w225675 D (v777704 p * a) ≤ w225675 D a := by
  exact w162205.trans
    (by simpa using mul_le_mul_of_nonneg_right (w345654 (D := D) p) (w603083 D a))

lemma w237489 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    w988864 i (i + 1) (w982008 e₁ e₂ e₃ A e x) ∧ w225675 D (w982008 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (w632775 R k w L) + 4 * s)
      := by
  unfold w982008 v272779
  refine ⟨w988864.v078602 fun u _ => w988864.v078602 fun v _ => w988864.v078602 fun m _ =>
    (w849728.v777704 _).f670928.mul (w988864.v227210 fun b _ => (w124771 A hA _ _ _ _).1), ?_⟩
  refine (w153394 fun u => w153394 fun v => w153394 fun m => w406323.trans
    (w536514 fun b => (w124771 A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [w632775, Fintype.card_sum, Fintype.card_bool]
  ring

end
end w357961.v810778.v518328
