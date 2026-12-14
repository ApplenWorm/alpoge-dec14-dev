module

public import P.M16048
public import P.M61141

@[expose] public section

namespace w357961.v810778.w047098
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G w865836 w536022 N : Type} [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : w862380 H G w536022 ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : w865836 × N ≃ v188849 l) (v₀ : H) (i₀ : G)
  (e : w412838 κ H w865836 w536022 ((Bool × Fin β) × N) (v188849 l)) (e' : H × Bool × Fin β ≃ Fin r)

def w983708 (x : H → Bool × Fin β → w689164 l) (b : w865836) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def w974096 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → w689164 l) : w654877 :=
  v777704 (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.v485831 e (a (.inr ((false, i₀), 0))) else 1) * T.v272779 e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def w797592 (κ : ℕ) (s : w599270) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → w689164 l) : w654877 :=
  v777704 (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (v777704 (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.w917848 fl κ s (w983708 ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def w963615 : ((w865836 → (H × G) × Fin ld × N → F) × (H × G → w689164 l)) ≃ (H × G → Fin (ld + 1) → w689164 l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma w033094 (h : w591428 fl) (x : H → Bool × Fin β → w689164 l) :
    ∑ θ : H × G → Fin (ld + 1) → w689164 l, ∏ v, w974096 T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (v133105 fl v q.1) q.2) =
      T.w917848 fl κ none (w983708 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (w963615 ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [w974096, w963615, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [w936349 h i₀ fun v Θ => (if v = v₀ then T.v485831 e Θ else 1) * T.v272779 e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (v133105 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma w675431 (h : w591428 fl) (s : w599270) (x : H → Bool × Fin β → w689164 l) :
    ∑ θ : H × G → Fin r → w689164 l, ∏ v, w797592 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (v133105 fl v q.1) q.2) =
      T.w917848 fl κ s (w983708 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [w797592, Sum.elim_inl, Sum.elim_inr]
  rw [w936349 h i₀ fun v (Θ : Fin r → w689164 l) => v777704 (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.w917848 fl κ s (w983708 ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → w689164 l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, w781523, prod_ite_eq', mem_univ, ite_true, key, w967944, Equiv.symm_apply_apply]

variable [Val] {T} (hd : w516496 1 T.w842519) (w573381 : ∀ v, w516496 1 (T.w934137 v))
  (hF : w323743 H G w865836 w536022 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma w732263 {ι : Type} {s : ℕ} {Φ : (ι → F) → w654877} (h : w516496 s Φ) (p : Prop) [Decidable p] :
    w516496 s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, w051011]

include hd w573381 hF
lemma w144493 (v : H) :
    w101355 ((2 * card G + 1) * 2 ^ l + 400404 * v791575 (card w865836) R σ) (w974096 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × v188849 l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine w550935 ((w624417 fun p : Bool × G => w174327 (K := v188849 l) (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _).mul
    ((w732263 (w444098 hd hF e fun _ => w843220.v910903 _) _).mul
      (w793335 w573381 hF e v (fun _ => w843220.v910903 _) (fun _ _ => w843220.v910903 _) fun _ _ => w843220.v910903 _))) (le_of_eq ?_)
  simp
  ring

lemma w938314 (t₀ : Fin β) (s : w599270) (v : H) :
    w101355 ((2 * card G * r + 2 * β) * 2 ^ l + 402 * v791575 (card w865836) R σ) (w797592 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × v188849 l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((w624417 fun p : Bool × G => w624417 fun t : Fin r => w174327 (K := v188849 l)
      (fun k => w843220.v910903 (Sum.inr (p, t), k)) fun k => w843220.v910903 (Sum.inr ((false, i₀), t), k)).mul
    ((w624417 fun t : Bool × Fin β => w174327 (K := v188849 l) (fun k => w843220.v910903 (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => w843220.v910903 (Sum.inl t, k)).mul (w732263 (w616378 hd w573381 hF fl s (X := fun a => w983708 ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => w843220.v910903 _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [w797592, funext_iff (β := fun _ : Fin r => w689164 l)]

include ε v₀ i₀ e in
lemma w606078 {fl} (h : w591428 fl) (hβ : 0 < β) : ∃ A : v900361.w767177 (w689164 l) H G β ld,
    (∀ (x : H → Bool × Fin β → w689164 l) s, ∑ θ : H × G → Fin (v900361.w469127 (card H) β ld s) → w689164 l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (v133105 fl v q.1) q.2) = T.w917848 fl κ s (w983708 ε x)) ∧
    ∀ s v, w101355 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * v791575 (card w865836) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => w974096 T ε v₀ i₀ e
    | some c => w797592 T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [w033094 T ε v₀ i₀ e h x, w675431 T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact w550935 (w144493 ε v₀ i₀ e hd w573381 hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact w550935 (w938314 fl ε v₀ i₀ e' hd w573381 hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end w357961.v810778.w047098
