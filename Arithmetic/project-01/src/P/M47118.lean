import P.M89167
import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M33804

namespace w217432

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def v987712 {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem w063139 {Ω : Type} (v : ℕ → Ω) : v987712 [] v = v := by
  funext i; simp [v987712]

theorem w900974 {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    v987712 (x :: w) v = fun i => Nat.casesOn i x (v987712 w v) := by
  funext i; cases i <;> simp [v987712]

theorem w623674 {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    v987712 w v i = w[i] := by
  simp [v987712, h]

theorem w311449 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    v987712 w v (n + i) = v i := by
  subst h; simp [v987712]

theorem v750849.w587039 (h : v750849 P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    v750849 Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem v750849.v560486 (h : v750849 P) : v750849 fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), w686899.v756711 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, w651995.v795985]⟩

theorem v750849.v873474 (h : v750849 P) (h' : v750849 Q) :
    v750849 fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), w686899.v756711 (Computable.const 4) (w686899.v756711 hφ hψ),
    fun a p _ v => by simp only [h, h', w651995.v795985]⟩

theorem v750849.comp {B : Type} [Primcodable B] (h : v750849 P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    v750849 fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .w876644 (l b) (φ (g b)),
    w686899.v756711 (Computable.const 6) (w686899.v756711 (w686899.v299010 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, w651995.v795985]⟩

theorem v750849.index {B : Type} [Primcodable B] (h : v750849 P) {g : B → A}
    (hg : Computable g) : v750849 fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem v750849.const {q : A → Prop} (hq : ComputablePred q) :
    v750849 fun a _ _ _ => q a := by
  classical
  exact ((w239940.v947633 hq w239940.v665726 w239940.v122109).eq w239940.v665726).w587039 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem w042675 (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : w651995) (v : ℕ → PadicAlgCl p) :
    (w651995.ex^[n] φ).v795985 p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.v795985 p (v987712 w v) := by
  induction n generalizing φ with
  | zero => simp [w063139]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [w900974]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [w900974] at hx⟩

theorem v750849.w250460 (h : v750849 P) {n : A → ℕ} (hn : Computable n) :
    v750849 fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (v987712 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => w651995.ex^[n a] (φ a), (w686899.iterate (h := fun _ c => Nat.pair 5 c)
    (w686899.v756711 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, w042675]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, w651995.v775217]

theorem v750849.w785399 {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : v750849 R)
    {l : A → List B} (hl : Computable l) :
    v750849 fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (w686899.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).v775217 s))
      (s := fun _ => (w651995.eq (.nat 0) (.nat 0)).v775217)
      (w686899.v756711 (Computable.const 4) (w686899.v756711
        (hφ.comp (Computable.fst.pair (w686899.v206528 Computable.snd))) (w686899.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [w651995.v795985]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem v750849.v167248 [Primcodable w340002] {e : w262670} (he : w052514 e) (h : v750849 P) :
    ComputablePred fun x : A × ℕ × List w340002 =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (w686899.w536098 he.sat (g := fun x : A × ℕ × List w340002 => ((x.2.1, (φ x.1).v775217), x.2.2))
    (((w686899.v206528 Computable.snd).pair (hφ.comp Computable.fst)).pair (w686899.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (w651995.w626759 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end w217432
