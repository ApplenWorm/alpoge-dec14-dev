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
def w624761 : Prop := ∀ (ι J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (σ T : ℕ)
  (ad : Fin T → ι)
  (tag : (ι → F) → J → w613442 → F) (val : (ι → F) → J → Kv → F), card J ≤ 2 ^ σ →
  (∀ j k, w843220 (tag · j k)) → (∀ j k, w843220 (val · j k)) → ∃ Θ : (v188849 T → ι → F) → w654877,
  w851932 (1000 * card J * (card w613442 + card Kv + 1) * (σ + T + 1) ^ 2) Θ ∧
    ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = v777704 (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
def v296077 : Prop := ∀ (ι J Kv : Type) [Fintype J] [Fintype Kv] (σ n : ℕ) (act : (ι → F) → J → F)
  (val : (ι → F) → J → Kv → F) (out : (ι → F) → Fin n → Kv → F), card J + n ≤ 2 ^ σ →
  (∀ j, w843220 (act · j)) → (∀ j k, w843220 (val · j k)) → (∀ j k, w843220 (out · j k)) →
  w516496 (10 ^ 5 * (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2) fun x =>
    v777704 (∀ i : Fin n, out x i = v844889 (act x · = 1) (val x) i)
def v228379 : Prop := ∀ (P : Type) [Fintype P] (T s σ : ℕ), s + card P + T < 2 ^ σ → 3 ≤ T →
  ∃ (D : Type) (_ : Fintype D) (Θ : (v188849 T → D ⊕ P → F) → w654877),
    card D ≤ 100 * (s + card P + 1) * (σ + T + 1) ∧
    w851932 (10 ^ 6 * (s + card P + 1) * (σ + T + 1) ^ 3) Θ ∧
    ∀ Φ : (v188849 T × P → F) → w654877, w646382 (s * 2 ^ T) Φ → ∃ d : v188849 T → D → F,
      ∀ x : v188849 T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
structure w675393 : Prop where
  mono : ∀ {T ι s s'} {Θ : (v188849 T → ι → F) → w654877}, w851932 s Θ → s ≤ s' → w851932 s' Θ
  loc : ∀ {T ι s} {Φ : (ι → F) → w654877}, w516496 s Φ → w851932 s fun x : v188849 T → ι → F => ∏ g, Φ (x g)
  mul : ∀ {T ι s s'} {Θ w223361 : (v188849 T → ι → F) → w654877}, w851932 s Θ → w851932 s' w223361 →
    w851932 (s + s') fun x => Θ x * w223361 x
  add : ∀ {T ι s s'} {Θ w223361 : (v188849 T → ι → F) → w654877}, w851932 s Θ → w851932 s' w223361 →
    w851932 (10 * (s + s') + T + 1) fun x => Θ x + w223361 x
  sum : ∀ {T ι B s} [Fintype B] {Θ : (v188849 T → ι ⊕ B → F) → w654877}, w851932 s Θ →
    w851932 (card B + s) fun x => ∑ b : v188849 T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp : ∀ {T ι κ s} {Θ : (v188849 T → ι → F) → w654877} {f : (κ → F) → ι → F}, w851932 s Θ →
    (∀ i, w843220 (f · i)) →
    w851932 s fun x => Θ fun g => f (x g)
  pc : ∀ {T ι s} {Θ : (v188849 T → ι → F) → w654877}, w851932 s Θ →
    w516496 (2 ^ T * s) fun x : v188849 T × ι → F => Θ fun g i => x (g, i)

variable {ι κ : Type} {s s' T : ℕ}

lemma w051011 : w516496 s fun _ : ι → F => 1 :=
  (w516496.w453232 (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 1) nofun).mono (by simp)
    fun _ => by simp

private lemma w927716 {v o : (ι → F) → F} (w573381 : w843220 v) (ho : w843220 o) {G : F → (ι → F) → w654877}
    {t : F → ℕ} (hG : ∀ c, w516496 (t c) fun y : ι ⊕ F → F =>
      if y (Sum.inr c) = 1 then G c (fun j => y (Sum.inl j)) else 1) :
    w516496 (4 + ∑ c, t c) fun x => if o x = 1 then G (v x) x else 1 := by
  have hr := w624417 fun c : F => w722664 (w843220.v910903 (Sum.inr c)) (w573381.w876644 Sum.inl) (ho.w876644 Sum.inl)
    fun u w z => u = v777704 (w = c) * z
  refine (w481191 (hr.mul (w516496.w453232 hG))).mono (by simp <;> omega)
    fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, w967944]
  rw [Finset.prod_eq_single (v x) (fun c _ hc => by simp [v777704, Ne.symm hc]) (by simp)]
  eta_reduce
  simp [v777704]

lemma w373682 (n : ℕ) : ∀ {ι : Type} (a : (ι → F) → Fin n → F) (o : (ι → F) → F)
    (f : (Fin n → F) → w654877),
    (∀ y, w849728 (f y)) → (∀ i, w843220 (a · i)) → w843220 o →
    ∃ s, s + 4 ≤ 5 * 2 ^ n ∧ w516496 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf ha ho
    exact ⟨1, by norm_num, (w516496.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => w849728.v947633 (hf 0) w849728.v122109).mono le_rfl fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    choose t ht hn using fun c : F => ih (ι := ι ⊕ F) (fun y => Fin.tail (a fun j => y (Sum.inl j)))
      (fun y => y (Sum.inr c)) (fun z => f (Fin.cons c z)) (fun _ => hf _)
      (fun i => (ha i.succ).w876644 _) (w843220.v910903 _)
    have hs := sum_le_sum fun c (_ : c ∈ univ) => ht c
    simp [sum_add_distrib] at hs
    exact ⟨_, by rw [pow_succ]; omega, (w927716 (G := fun c x => f (Fin.cons c (Fin.tail (a x))))
      (ha 0) ho hn).mono le_rfl fun x => by rw [Fin.cons_self_tail]⟩

private lemma w177877 (G : (Unit → F) → w654877) (c : F) :
    ∑ b : Unit → F, v777704 (b () = c) * G b = G fun _ => c := by
  rw [Fintype.sum_eq_single fun _ => c]
  · simp [v777704]
  · intro b hb
    rw [w689352, zero_mul]
    exact fun e => hb (funext fun _ => e)

theorem w322075 (ι : Type) [Fintype ι] (Φ : (ι → F) → w654877) (hΦ : ∀ x, w849728 (Φ x) := by w356400) :
    w516496 (8 * 2 ^ card ι) Φ := by
  let e := Fintype.equivFin ι
  obtain ⟨s, hs, h⟩ := w373682 (card ι) (ι := ι ⊕ Unit) (fun y i => y (Sum.inl (e.symm i)))
    (fun y => y (Sum.inr ())) (fun z => Φ fun j => z (e j)) (fun _ => hΦ _) (fun _ => w843220.v910903 _)
    (w843220.v910903 _)
  refine (w481191 ((w722664 (w843220.v910903 (Sum.inr ())) (w843220.v910903 (Sum.inr ())) (w843220.v910903 (Sum.inr ()))
    fun u _ _ => u = 1).mul h)).mono (by simp <;> omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, w177877]
  simp

private lemma w929904 (arg : w574571 → ι) (rel : w107230) : w516496 1 fun x => rel.ev fun t => x (arg t) :=
  ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => Sum.inl (arg t), fun _ => rel, by simp,
    by simp, fun x => by simp⟩

lemma w972551 {b : (ι → F) → F} (hb : w843220 b) (arg : w574571 → ι) (rel : w107230) :
    w516496 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with r | ⟨tb, g, l⟩
  · refine (w927716 (G := fun c x => (r ![c, x (arg (Sum.inl 1)), x (arg (Sum.inl 2))] : w654877))
      (w843220.v910903 (arg (Sum.inl 0))) hb fun c => w516496.val (w843220.v910903 (Sum.inr c))
      (w843220.v910903 (Sum.inl (arg (Sum.inl 1)))) (w843220.v910903 (Sum.inl (arg (Sum.inl 2)))) fun u v w =>
        if u = 1 then (r ![c, v, w] : w654877) else 1).mono (by simp) fun x => ?_
    simp only [w107230.ev, Sum.elim_inl]
    congr
    ext t
    fin_cases t <;> rfl
  have h := w929904 (ι := ι ⊕ Unit)
    (Sum.elim (fun t => if t = 0 then Sum.inr () else Sum.inl (arg (Sum.inl t)))
    fun k => Sum.inl (arg (Sum.inr k))) (Sum.inr (tb, id, l) : w107230)
  refine (w481191 ((w722664 (w843220.v910903 (Sum.inr ())) (hb.w876644 Sum.inl)
    (w843220.v910903 (Sum.inl (arg (Sum.inl 0))))
    fun u w z => u = v777704 (w = 1) * g z).mul h)).mono (by simp) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, w177877]
  eta_reduce
  by_cases hx : b x = 1 <;> simp [w107230.ev, hx, v777704]

theorem w423354 : w824982 := by
  rintro ι s Φ b hb ⟨A, w915899, _, _, arg, rel, hA, hC, hΦ⟩
  refine (w481191 ((w613196 fun c => w972551 (hb.w876644 Sum.inl) (arg c) (rel c)).mul
    (w624417 fun a => w722664 (hb.w876644 Sum.inl) (w843220.v910903 (Sum.inr a)) (w843220.v910903 (Sum.inr a))
      fun u w _ => u ≠ 1 → w = 0))).mono (by omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  by_cases hx : b x = 1
  · simp [hx, hΦ]
  · simp [hx, v777704, ← funext_iff]

lemma w237577 {X A B : Type} [Fintype X] [Fintype A] [Fintype B] (f : (X → A ⊕ B → F) → w654877) :
    ∑ u, f u = ∑ a : X → A → F, ∑ b : X → B → F, f fun g => Sum.elim (a g) (b g) := by
  exact (((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ =>
    (Equiv.sumArrowEquivProdArrow A B F).symm)).sum_comp f).symm.trans
    (Fintype.sum_prod_type' fun (a : X → A → F) (b : X → B → F) => f fun g => Sum.elim (a g) (b g))

variable {Θ w223361 : (v188849 T → ι → F) → w654877}
lemma w322627 (h : w851932 s Θ) (hs : s ≤ s') (e : ∀ x, w223361 x = Θ x) : w851932 s' w223361 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).trans (h3 x)⟩
lemma w599661 {Ψ : (v188849 T × ι → F) → w654877} (h : w516496 s Ψ) :
    w851932 s fun x => ∏ g, Ψ fun p => x (g + p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t =>
    (arg c t).elim (fun p => (p.1, Sum.inl p.2)) fun a => (0, Sum.inr a),
    rel, h1, h2, fun x => ?_⟩
  simp only [h3, ← w763400]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with p | a <;> simp [hp]
lemma w256543 {B : Type} [Fintype B] {Θ : (v188849 T → ι ⊕ B → F) → w654877} (h : w851932 s Θ) :
    w851932 (card B + s) fun x => ∑ b : v188849 T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1,
    ((arg c t).2.elim (Sum.elim Sum.inl fun b => Sum.inr (Sum.inl b)) fun a => Sum.inr (Sum.inr a) :
      ι ⊕ (B ⊕ A))), rel,
    by simp <;> omega, by omega, fun x => ?_⟩
  rw [w237577]
  simp only [h3]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => prod_congr rfl fun g _ =>
    prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, (i | i) | i⟩ <;> simp [hp]
lemma w203413 (h : w851932 s Θ) (h' : w851932 s' w223361) : w851932 (s + s') fun x => Θ x * w223361 x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', w638117, w860464, h2', w977972⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance,
    Sum.elim (fun c t => ((arg c t).1, (arg c t).2.map id .inl))
    fun c t => ((arg' c t).1, (arg' c t).2.map id .inr), Sum.elim rel w638117,
    by simp <;> omega, by simp <;> omega, fun x => ?_⟩
  simp only [h3, w977972]
  rw [w237577, sum_mul_sum]
  simp [← prod_mul_distrib, Fintype.prod_sum_type, Sum.elim_map, Function.comp_def]
lemma w673907 {f : (κ → F) → ι → F} (h : w851932 s Θ) (hf : ∀ i, w843220 (f · i)) :
    w851932 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose j φ hj using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map j id),
    fun c => (rel c).v121055 fun t => (arg c t).2.elim φ fun _ => id, h1, h2, fun x => ?_⟩
  simp only [h3, w107230.w606434]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | a⟩ <;> simp [hp, hj]
lemma w296704 (h : w851932 s Θ) : w516496 (2 ^ T * s) fun x : v188849 T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨v188849 T × A, v188849 T × C, inferInstance, inferInstance, fun p t =>
    (arg p.2 t).2.map (p.1 + (arg p.2 t).1, ·) (p.1 + (arg p.2 t).1, ·), fun p => rel p.2,
    by simp [h1], by simp [h2],
    fun x => ?_⟩
  simp only [h3]
  rw [← (Equiv.curry (v188849 T) A F).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases hp : arg c t with ⟨d, i | b⟩ <;> simp [hp]
lemma w414678 (h : w851932 s Θ) (b : ι) (v : F) : ∃ w223361 : (v188849 T → ι → F) → w654877, w851932 (10 * s) w223361 ∧
    ∀ x c, (∀ g, x g b = c) → w223361 x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hf : w843220 fun y : v188849 T × (ι ⊕ A) → F => (v777704 (y (0, Sum.inl b) = v) : F) :=
    (w843220.v910903 ((0 : v188849 T), (Sum.inl b : ι ⊕ A))).map fun u => v777704 (u = v)
  refine ⟨_, w322627 (w256543 (w599661 ((w613196 fun c => w972551 hf (arg c) (rel c)).mul
    (w624417 fun a => w722664 (w843220.v910903 (0, Sum.inl b)) (w843220.v910903 (0, Sum.inr a))
      (w843220.v910903 (0, Sum.inr a))
      fun u w _ => u ≠ v → w = 0)))) (by omega) fun _ => rfl, fun x c hx => ?_⟩
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, hx]
  by_cases hc : c = v
  · subst hc
    simp [v777704, h3]
  · simp only [ne_eq, hc, v810778.w864118, zero_ne_one, ↓reduceIte, prod_const_one, one_mul,
      not_false_eq_true, true_implies,
      v810778.w781523]
    rw [Fintype.sum_eq_single 0 fun u hu => w689352 fun h => hu (funext fun g => funext (h g))]
    simp
lemma w737929 {b : v188849 T → F} (h : ∀ g i, b (g + Pi.single i 1) = b g) (g) : b g = b 0 := by
  have key : ∀ S : Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [sum_insert hj, add_comm]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g j) with e | e <;> simp [e, h, ih]
  simpa [Finset.univ_sum_single] using key univ
lemma w413424 (h : w851932 s Θ) (h' : w851932 s' w223361) : w851932 (10 * (s + s') + T + 1) fun x => Θ x + w223361 x := by
  obtain ⟨P, hP, w188036⟩ := w414678 (w673907 (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h
    fun _ => w843220.v910903 _) (Sum.inr ()) 0
  obtain ⟨Q, hQ, w137746⟩ := w414678 (w673907 (κ := ι ⊕ Unit) (f := fun y i => y (Sum.inl i)) h'
    fun _ => w843220.v910903 _) (Sum.inr ()) 1
  refine w322627 (w256543 (w203413 (w203413 hP hQ) (w599661 (w624417 fun i : Fin T =>
    w722664 (w843220.v910903 (0, Sum.inr ())) (w843220.v910903 (Pi.single i 1, Sum.inr ())) (w843220.v910903 (0, Sum.inr ()))
      fun u w _ => u = w)))) (by simp <;> omega) fun x => ?_
  have w482264 := fun c => w188036 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  have w243618 := fun c => w137746 (fun g => Sum.elim (x g) fun _ => c) c fun _ => rfl
  rw [← Fintype.sum_of_injective (fun (c : F) (_ : v188849 T) (_ : Unit) => c)
    (fun c c' e => congrFun (congrFun e 0) ()) _ _ ?_ fun _ => rfl]
  · rw [show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
    simp [w482264, w243618]
  · intro u hu
    simp only [Sum.elim_inr, add_zero, v810778.w781523]
    rw [w689352, mul_zero]
    intro w264725
    exact hu ⟨u 0 (), funext fun g => funext fun _ =>
      (w737929 (b := fun g => u g ()) (fun g i => (w264725 g i).symm) g).symm⟩

theorem w797114 : w675393 :=
  ⟨fun h hs => w322627 h hs fun _ => rfl,
    fun h => w322627 (w599661 (w609473 h fun i => ((0 : v188849 _), i))) le_rfl fun x => by simp,
    w203413, w413424, w256543, w673907, w296704⟩
lemma w851932.lift' {V V' : Val} (h : V.Le V') {Θ : (v188849 T → ι → F) → w654877} (H : @w851932 V _ _ s Θ) :
    @w851932 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hr using fun c => w107230.v768555 h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
(hr c _).symm)⟩
lemma w851932.lift (H : @w851932 Val.v509967 _ _ s Θ) : w851932 s Θ := w851932.lift' (Val.w247702 _) H
end
end w357961.v810778
