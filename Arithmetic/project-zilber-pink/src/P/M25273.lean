module

public import P.M77116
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
variable [V₀ : Val]
lemma w935483 (p q : Prop) : (v777704 (p ∧ q) : w654877) = v777704 p * v777704 q := (w123454 p q).symm
lemma w807731 {J : Type} [Fintype J] (p : J → Prop) : (v777704 (∀ j, p j) : w654877) = ∏ j, v777704 (p j) :=
  (w781523 p).symm
lemma w285766.w963056 {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (v777704 (p b) : w654877) = v777704 q := by
  simp only [h, ← w123454]
  simp [w077934]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → w654877}

namespace w516496
lemma mono (h : w516496 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : w516496 s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : w516496 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, w843220 fun x => g x i) :
    w516496 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).v121055 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [w107230.w606434]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) (hk : w843220 k) (p : F → F → F → w654877)
    (hp : ∀ a b c, w849728 (p a b c) := by w356400) : w516496 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma w939384 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.v753664 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, w843220 (g · k)) : w516496 1 fun x => v810778.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [w107230.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @w516496 V _ s Φ) : @w516496 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => w107230.v768555 h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : w646382 s Φ) : w516496 s Φ := lift' (Val.w247702 _) H
lemma v122109 {f g k : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) (hk : w843220 k) (p : F → F → F → Prop) :
    w516496 1 fun x => v777704 (p (f x) (g x) (k x)) := val hf hg hk fun a b c => v777704 (p a b c)
lemma w453232 {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → w654877} (h : ∀ j, w516496 (s j) (Φ j)) :
    w516496 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (w161527 _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : w516496 s Φ) (h' : w516496 s' Ψ) : w516496 (s + s') fun x => Φ x * Ψ x :=
  (w453232 (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma v873474 {p q : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x)) (h' : w516496 s' fun x => v777704 (q x)) :
    w516496 (s + s') fun x => v777704 (p x ∧ q x) := (h.mul h').mono le_rfl fun x => w123454 _ _
lemma v078602 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → w654877} (h : w516496 s Φ) :
    w516496 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (w968454 _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : w516496 s fun x => v777704 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    w516496 (Fintype.card B + s) fun x => v777704 (q x) :=
  h.v078602.mono le_rfl fun x => w285766.w963056 (p := fun b => p (Sum.elim x b)) (f x) (e x)
end w516496

private lemma w222454 (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma w265532 (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases w222454 a with rfl | rfl <;> rcases w222454 b with rfl | rfl <;> rcases w222454 c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma w285766.w452360 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, w843220 fun x => a x i) →
    (∀ i, w843220 fun x => b x i) → w843220 ci → w843220 co →
    w516496 (5 * n + 1) fun x =>
      v777704 (co x = 1 ↔ w733006 (a x) < w733006 (b x) ∨ w733006 (a x) = w733006 (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci w734129
    exact w516496.mono (w516496.v122109 w734129 hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [w410035]
  | succ n ih =>
    intro ι a b ci co ha hb hci w734129
    have E := w843220.v910903 (ι := ι ⊕ Bool) (.inr false)
    have C := w843220.v910903 (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, w733006 v = (v 0).val + 2 * w733006 fun i => v i.succ := fun v => by
      simp only [w410035, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine w516496.mono (w516496.elim (w516496.v873474 (w516496.v873474 (w516496.v873474
      (w516496.v122109 E ((ha 0).w876644 Sum.inl) ((hb 0).w876644 Sum.inl) fun e u v => e = u + v)
      (w516496.v122109 E C (hci.w876644 Sum.inl) fun e c d => e = 0 → c = d))
      (w516496.v122109 E C ((hb 0).w876644 Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).w876644 Sum.inl) (fun i => (hb i.succ).w876644 Sum.inl) C
        (w734129.w876644 Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact w265532 ..

private lemma w000292 (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.v777704 (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.v777704 (A' < B')) ↔ t () = Comp.v777704 (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases w222454 u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.v777704, ← key]

lemma w516496.v729578 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, w843220 fun x => a x i) (hb : ∀ i, w843220 fun x => b x i) (ha' : ∀ i, w843220 fun x => a' x i)
    (hb' : ∀ i, w843220 fun x => b' x i) : w516496 (5 * (n + n') + 3) fun x =>
      v777704 (w733006 (a x) * 2 ^ n' + w733006 (a' x) < w733006 (b x) * 2 ^ n' + w733006 (b' x)) := by
  have u := w843220.v910903 (ι := ι ⊕ Unit) (.inr ())
  exact w516496.mono (w516496.elim (w516496.v873474 (w285766.w452360 n' (fun i => (ha' i).w876644 Sum.inl)
    (fun i => (hb' i).w876644 Sum.inl) (w843220.const 0) u)
    (w285766.w452360 n (fun i => (ha i).w876644 Sum.inl) (fun i => (hb i).w876644 Sum.inl) u (w843220.const 1)))
    (fun x _ => Comp.v777704 (w733006 (a' x) < w733006 (b' x))) fun x t =>
      w000292 t (w733006 (a x)) (w733006 (b x)) (w733006 (a' x)) (w733006 (b' x)) _ (w513146 _) (w513146 _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma w200800 (a : F) : v777704 (a = 1) = a := Comp.w077934 a
lemma w401149 : w516496 s Φ ↔ ∃ (A w915899 : Type) (_ : Fintype A) (_ : Fintype w915899) (arg : w915899 → w574571 → ι ⊕ A)
    (rel : w915899 → w107230), card A ≤ s ∧ card w915899 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma w550935 (h : w516496 s Φ) (hs : s ≤ s') : w516496 s' Φ := h.mono hs fun _ => rfl
lemma w987486 (h : w516496 s Φ) (e : ∀ x, Ψ x = Φ x) : w516496 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma w609473 (h : w516496 s Φ) (r : ι → κ) : w516496 s fun x => Φ fun i => x (r i) :=
  h.comp fun i => w843220.v910903 (r i)
lemma w722664 {f g k : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) (hk : w843220 k) (p : F → F → F → Prop) :
    w516496 1 fun x => v777704 (p (f x) (g x) (k x)) := w516496.v122109 hf hg hk p
lemma w613196 {J : Type} [Fintype J] {Φ : J → (ι → F) → w654877} (h : ∀ j, w516496 s (Φ j)) :
    w516496 (Fintype.card J * s) fun x => ∏ j, Φ j x := (w516496.w453232 h).mono (by simp) fun _ => rfl
lemma w782360 {p q : (ι → F) → Prop} (h : w516496 s fun x => v777704 (p x))
    (h' : w516496 s' fun x => v777704 (q x)) : w516496 (s + s') fun x => v777704 (p x ∧ q x) := h.v873474 h'
lemma w624417 {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, w516496 s fun x => v777704 (p j x)) : w516496 (Fintype.card J * s) fun x => v777704 (∀ j, p j x) :=
  (w613196 h).mono le_rfl fun x => w781523 fun j => p j x
lemma w481191 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → w654877} (h : w516496 s Φ) :
    w516496 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.v078602
lemma w243959 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : w516496 s fun x => v777704 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : w516496 (Fintype.card B + s) fun x => v777704 (q x) :=
  h.elim f e

lemma w523590.use [Fintype κ] {g : (ι → F) → κ → F} (h : w523590 s g) {Φ : (ι ⊕ κ → F) → w654877}
    (h' : w516496 s' Φ) : w516496 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  w987486 (w481191 ((w516496.lift h).mul h')) fun x => (w967944 (g x) fun b => Φ (Sum.elim x b)).symm

def v857391 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def v844889 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ v857391 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma w860225 (h : S j) : v857391 S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma w165958 (h : S i) (h' : S j) (e : v857391 S i = v857391 S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → v857391 S i < v857391 S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma w557839 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ v857391 S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => v857391 S j)
    (fun j hj => Finset.mem_range.2 (w860225 (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => w165958 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma w329456 (h : S j) : v844889 S v (v857391 S j) = v j := by
  have hx : ∃ i, S i ∧ v857391 S i = v857391 S j := ⟨j, h, rfl⟩
  rw [v844889, dif_pos hx, w165958 hx.choose_spec.1 h hx.choose_spec.2]
lemma w944709 {n : ℕ} (h : #{j | S j} ≤ n) : v844889 S v n = 0 := by
  rw [v844889, dif_neg]
  rintro ⟨j, hj, e⟩
  have := w860225 hj
  omega
end

end
end w357961.v810778
