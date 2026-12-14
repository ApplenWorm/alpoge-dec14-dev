module

public import P.M25273
import P.M14130

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
def w824982 : Prop := ∀ (ι : Type) (s : ℕ) (Φ : (ι → F) → w654877) (b : (ι → F) → F), w843220 b → w516496 s Φ →
  w516496 (10 * s) fun x => if b x = 1 then Φ x else 1
def w321537 : Prop := ∀ (ι J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (σ : ℕ)
  (tag : (ι → F) → J → w613442 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, w843220 (tag · j k)) → (∀ j k, w843220 (val · j k)) →
  w516496 (1000 * card J * (card w613442 + card Kv + 1) * (σ + 1) ^ 2) fun x =>
    v777704 (∀ j j', tag x j = tag x j' → val x j = val x j')
def w624761 : Prop := ∀ (ι J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (σ T : ℕ) (ad : Fin T → ι)
  (tag : (ι → F) → J → w613442 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, w843220 (tag · j k)) → (∀ j k, w843220 (val · j k)) → ∃ Θ : (v188849 T → ι → F) → w654877,
  w851932 (1000 * card J * (card w613442 + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = v777704 (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def v296077 : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, w843220 (act · j)) → (∀ j k, w843220 (val · j k)) → (∀ j k, w843220 (out · j k)) →
  w516496 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    v777704 (∀ i : Fin n, out x i = v844889 (act x · = 1) (val x) i)
def v228379 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (v188849 T → D ⊕ P → F) → w654877),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧ w851932 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (v188849 T × P → F) → w654877, w646382 (s * 2 ^ T) Φ → ∃ d : v188849 T → D → F,
      ∀ x : v188849 T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure w675393 : Prop where
  mono : ∀ {T ι s s'} {Θ : (v188849 T → ι → F) → w654877}, w851932 s Θ → s ≤ s' → w851932 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → w654877}, w516496 s Φ → w851932 s fun x : v188849 T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ w223361 : (v188849 T → ι → F) → w654877}, w851932 s Θ → w851932 s' w223361 → w851932 (s + s') fun x => Θ x * w223361 x
  add : ∀ {T ι s s'} {Θ w223361 : (v188849 T → ι → F) → w654877}, w851932 s Θ → w851932 s' w223361 →
    w851932 (10 * (s + s') + T + 1) fun x => Θ x + w223361 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (v188849 T → ι ⊕ B → F) → w654877}, w851932 s Θ →
    w851932 (card B + s) fun x => ∑ b : v188849 T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (v188849 T → ι → F) → w654877} {f : (κ → F) → ι → F}, w851932 s Θ → (∀ i, w843220 (f · i)) →
    w851932 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (v188849 T → ι → F) → w654877}, w851932 s Θ →
    w516496 (2 ^ T * s) fun x : v188849 T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma w051011 : w516496 s fun _ : ι → F => 1 :=
  (w516496.w453232 (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp

lemma w373682 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F) (f : (Fin n → F) → w654877),
    (∀ y, w849728 (f y)) → (∀ i, w843220 (a · i)) → w843220 o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ w516496 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, w987486 (w516496.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).v947633 .v122109) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v : ∀ t, w843220 fun x : ι ⊕ F → F => x (.inr t) := fun t => w843220.v910903 _
    have k := fun c : F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).w876644 Sum.inl) (v c)
    obtain ⟨s0, h0, w450000⟩ := k 0
    obtain ⟨s1, h1, w456038⟩ := k 1
    refine ⟨_, ?_, w987486 (w481191 ((w624417 fun c => w722664 ((ha 0).w876644 Sum.inl) (ho.w876644 Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (w450000.mul w456038))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
theorem w322075 (ι : Type) [Fintype ι] (Φ : (ι → F) → w654877) (hΦ : ∀ x, w849728 (Φ x) := by w356400) :
    w516496 (8 * 2 ^ card ι) Φ := by
  obtain ⟨s, h, k⟩ := w373682 (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => w843220.v910903 _)
    (w843220.v910903 _)
  refine w987486 (w550935 (w481191 ((w722664 (w843220.v910903 (.inr ())) (w843220.v910903 (.inr ())) (w843220.v910903 (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (w967944 (1 : Unit → F) fun b => if b () = 1 then Φ x else 1).symm
private lemma w929904 (arg : w574571 → ι) (rel : w107230) : w516496 1 fun x => rel.ev fun t => x (arg t) :=
  w401149.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
private lemma w782339 {b : (ι → F) → F} (hb : w843220 b) (arg : Fin 3 → ι) (rel : (Fin 3 → F) → SignType) :
    w516496 8 fun x => if b x = 1 then (rel fun t => x (arg t) : SignType) else 1 := by
  have v : ∀ t, w843220 fun x : ι ⊕ F → F => x (.inr t) := fun t => w843220.v910903 _
  have w : ∀ t, w843220 fun x : ι ⊕ F → F => x (.inl (arg t)) := fun t => w843220.v910903 _
  have k := fun c => w516496.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q] : SignType) else 1
  refine w987486 (w550935 (w481191 ((w624417 fun c => w722664 (w 0) (hb.w876644 Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e : (fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
lemma w972551 {b : (ι → F) → F} (hb : w843220 b) (arg : w574571 → ι) (rel : w107230) :
    w516496 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact w782339 hb (fun t => arg (.inl t)) rel
  have v : w843220 fun x : ι ⊕ Unit → F => x (.inr ()) := w843220.v910903 _
  refine w987486 (w550935 (w481191 ((w722664 (hb.w876644 Sum.inl) (w843220.v910903 (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (w929904 (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e : ∀ (c : F) (G : F → w654877), ∑ u : Unit → F, v777704 (u () = c) * G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using w967944 (fun _ : Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h : b x = 1 <;> simp [h, w107230.ev]
theorem w423354 : w824982 := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := w401149.1 h
  refine w987486 (w550935 (w481191 ((w613196 fun c => w972551 (hb.w876644 Sum.inl) (arg c) (rel c)).mul
    (w624417 fun a : A => w722664 (hb.w876644 Sum.inl) (w843220.v910903 (.inr a)) (w843220.v910903 (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx : b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (w967944 (K := w654877) (0 : A → F) fun _ => 1).symm

lemma w237577 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → w654877) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl

variable {Θ w223361 : (v188849 T → ι → F) → w654877}
lemma w322627 (h : w851932 s Θ) (hs : s ≤ s') (e : ∀ x, w223361 x = Θ x) : w851932 s' w223361 := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
lemma w599661 {Ψ : (v188849 T × ι → F) → w654877} (h : w516496 s Ψ) :
    w851932 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := w401149.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← w763400]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
lemma w256543 {B : Type} [Fintype B] {Θ : (v188849 T → ι ⊕ B → F) → w654877} (h : w851932 s Θ) :
    w851932 (card B + s) fun x => ∑ b : v188849 T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, w237577]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
lemma w203413 (h : w851932 s Θ) (h' : w851932 s' w223361) : w851932 (s + s') fun x => Θ x * w223361 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', w638117, w456038, w475049, w303567⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel w638117, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, w303567, w237577, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
lemma w673907 {f : (κ → F) → ι → F} (h : w851932 s Θ) (hf : ∀ i, w843220 (f · i)) :
    w851932 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).v121055 fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [w107230.w606434]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
lemma w296704 (h : w851932 s Θ) : w516496 (2 ^ T * s) fun x : v188849 T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine w401149.2 ⟨v188849 T × A, v188849 T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1 + (arg c.2 t).1, ·) (c.1 + (arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
lemma w414678 (h : w851932 s Θ) (b : ι) (v : F) : ∃ w223361 : (v188849 T → ι → F) → w654877, w851932 (10 * s) w223361 ∧
    ∀ x c, (∀ g, x g b = c) → w223361 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb : w843220 fun x : v188849 T × (ι ⊕ A) → F => v777704 (x (0, .inl b) = v) :=
    (w843220.v910903 _).map fun c => v777704 (c = v)
  refine ⟨_, w322627 (w256543 (w599661 ((w613196 fun c => w972551 hb (arg c) (rel c)).mul
    (w624417 fun a : A => w722664 hb (w843220.v910903 (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx : c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, w781523] using (w967944 (K := w654877) (0 : v188849 T → A → F) fun _ => 1)
lemma w737929 {b : v188849 T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
lemma w413424 (h : w851932 s Θ) (h' : w851932 s' w223361) : w851932 (10 * (s + s') + T + 1) fun x => Θ x + w223361 x := by
  obtain ⟨A, a1, a2⟩ := w414678 (w673907 (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => w843220.v910903 _) (.inr ()) 0
  obtain ⟨B, w747348, w583709⟩ := w414678 (w673907 (f := fun (x : ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => w843220.v910903 _) (.inr ()) 1
  refine w322627 (w256543 (w203413 (w599661 (w624417 fun i : Fin T => w722664 (w843220.v910903 (Pi.single i 1, .inr ()))
    (w843220.v910903 (0, .inr ())) (w843220.v910903 (0, .inr ())) fun p q _ => p = q)) (w203413 a1 w747348))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c : F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1) * if c = 1 then w223361 x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ : Finset F) = {0, 1} from rfl]; simp
  · by_contra w713276
    rw [w781523] at w713276
    have := w703454 (left_ne_zero_of_mul w713276)
    exact hu ⟨u 0 (), funext₂ fun g _ => (w737929 (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, w583709 _ c fun _ => rfl]; simp

theorem w797114 : w675393 := ⟨fun h hs => w322627 h hs fun _ => rfl,
  fun h => w322627 (w599661 (w609473 h (0, ·))) le_rfl fun _ => by simp, w203413, w413424, w256543, w673907, w296704⟩
lemma w851932.lift' {V V' : Val} (h : V.Le V') {Θ : (v188849 T → ι → F) → w654877} (H : @w851932 V _ _ s Θ) :
    @w851932 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose w638117 r e using fun c => w107230.v768555 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), w638117, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
lemma w851932.lift (H : @w851932 Val.v509967 _ _ s Θ) : w851932 s Θ := w851932.lift' (Val.w247702 _) H
end
end w357961.v810778
