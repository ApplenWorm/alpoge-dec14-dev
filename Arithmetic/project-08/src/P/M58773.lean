module

public import P.M78752
public import P.M55284
public import P.M17604
import P.M44891
import P.M55494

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

variable {ι κ κ' : Type} {T : ℕ}

structure w926654 where
  f670928 : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add w926654 := ⟨fun p q => ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def w926654.Le (p q : w926654) : Prop := p.f670928 ≤ q.f670928 ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def v769418 {S : Type} (z : v188849 T → ι → F) (a b : v188849 T → S → F) : v188849 T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (w196953 : Frame) (h i : ℕ) (p : w926654) [Fintype ι] (f : (v188849 T → ι → F) → w654877) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (v188849 T → ι ⊕ Bool × S → F) → w654877), card S ≤ p.S ∧ w152878 p.s p.α B ∧
    (∀ x, w225675 w196953.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ w988864 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + w196953.s ≤ h →
      w379601 w196953 h i p.f670928 c (fun z (a b : v188849 T → S → F) => f z * v777704 (a = b)) fun z a b => B (v769418 z a b)

def w777142 (s α a : ℕ) (f : (v188849 T → ι → F) → w654877) (g : (v188849 T → κ → F) → w654877) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (v188849 T → ι ⊕ A → F) → w654877) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @w152878 Val.v509967 _ _ s α L ∧ (∀ x, w849728 (L x)) ∧ (∀ k, w843220 (r · k)) ∧
    ∀ x, f x = ∑ u : v188849 T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def w034797 {Q J w613442 Kv : Type} [Fintype Q] (x : v188849 T → Q × J × ((Bool ⊕ w613442) ⊕ Kv) → F) : w654877 :=
  ∏ g, ∏ q, w682678 fun p => x g (q, p)
def w489190 {Q J w613442 Kv : Type} [Fintype Q] (x : v188849 T → Q × J × (w613442 ⊕ Kv) → F) : w654877 :=
  ∏ g, ∏ q, v648205 fun p => x g (q, p)
def w362597 {J w613442 Kv : Type} (x : v188849 T → J × ((Bool ⊕ w613442) ⊕ Kv) → F) : w654877 :=
  w682678 (J := v188849 T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (v188849 T → ι → F) → w654877) (g : (v188849 T → κ → F) → w654877) (x : v188849 T → ι ⊕ κ → F) : w654877 :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (w196953 : Frame) (T h i : ℕ) (p : w926654)
def v505362 (W N τ v : ℕ) : Prop := ∀ (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card w613442 ≤ τ → card Kv ≤ v → Box w196953 h i p (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
def w450218 (W N b : ℕ) : Prop := ∀ (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card w613442 + card Kv ≤ b → Box w196953 h i p (w489190 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
def w839467 (N τ v : ℕ) : Prop := ∀ (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv],
  card J ≤ N → card w613442 ≤ τ → card Kv ≤ v → Box w196953 h i p (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv))
end

def w038836 (V : Val) (w196953 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  w196953.Flat i₀ i₁ h ∧ w196953.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, w448583 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.v753664 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ w196953.D

section
variable {s s' α α' a a' : ℕ} {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877} {k : (v188849 T → κ' → F) → w654877}
lemma w777142.mono (H : w777142 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : w777142 s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @w379299.mono Val.v509967 _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma w777142.trans (H : w777142 s α a f g) (H' : w777142 s' α' a' g k) : w777142 (s + s') (α + α') (a + a') f k := by
  let := Val.v509967
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, w843220 (φ · j) := by
    rintro (j | j)
    exacts [(hr j).w876644 ρ, .v910903 _]
  have w973590 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.w876644 ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => w629388 (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', w237577, mul_sum, mul_assoc, φ, w973590, Sum.elim_inr]
lemma w777142.comp (r : (ι → F) → κ → F) (hr : ∀ j, w843220 (r · j)) : w777142 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.v509967
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (w379299.v807956 w051011).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .v122109, fun j => (hr j).w876644 _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {w196953 : Frame} {h i i₁ : ℕ} {p q : w926654}
private lemma Box.w399494 (H : Box w196953 h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box w196953 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, w694113, w033666⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans w033666, hB.mono e2 w694113 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box w196953 h i p f) (e : p.Le q) (hF : w196953.Flat i (i + q.f670928) h) : Box w196953 h i q f := by
  refine Box.w399494 (p := { p with f670928 := q.f670928 }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.v125779 (hF.v121055 (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box w196953 h i p f) (e : ∀ x, f' x = f x) : Box w196953 h i p f' := by rwa [funext e]
lemma Box.v376620 (H : @w152878 Val.v509967 _ _ s α f) (hf : ∀ x, w849728 (f x)) : Box w196953 h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (w379299.w933183 H).w876644 _,
    fun x => ⟨by simpa using (hf _).w847700, (hf _).f670928⟩, fun c _ =>
      (w379601.v419109 _).congr (fun _ _ _ => rfl) fun z a b => by simp [v769418, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def w163746 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma w725352 (z : v188849 T → ι → F) (a b : v188849 T → S ⊕ S' → F) (g : v188849 T) :
    v769418 z a b g ∘ w163746 = v769418 z (w589306 _ S S' a).1 (w589306 _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma w977096 (w : v188849 T → κ → F) (z : v188849 T → ι → F) (a b : v188849 T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => v769418 z a b g (.inr (p.1, .inr p.2))) =
      v769418 w (w589306 _ S S' a).2 (w589306 _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.v239660 {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (v188849 T → (ι ⊕ Bool × S) ⊕ A → F) → w654877)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, w843220 (r · j)) (hL : w152878 s α L)
    (hn : ∀ x, w225675 w196953.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ w988864 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + w196953.s ≤ h → w379601 w196953 h i e c (fun z (a b : v188849 T → S → F) => f z * v777704 (a = b))
      fun z a b => ∑ u : v188849 T → A → F, L (fun g => Sum.elim (v769418 z a b g) (u g)) *
        g fun h => r (Sum.elim (v769418 z a b h) (u h))) (H' : Box w196953 h (i + e) p g) :
    Box w196953 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, w109975, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map w163746 id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, w843220 (φ · j) := by
    rintro (j | j)
    exacts [(hr j).w876644 ρ, .v910903 _]
  have w973590 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ w163746) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : v188849 T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.w876644 ρ).mul (hB.comp φ hφ)).v078602.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (w645316 _ _).trans ((w749330 (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact w186693 (hn _).1 (w109975 _).1
    · rw [add_right_comm]
      rfl
  · change w988864 0 (i + (e + p.f670928)) _
    rw [← add_assoc]
    exact w988864.v078602 fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (w109975 _).2
  change c + (m + card A + p.cm) * 2 ^ T + w196953.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).v758983 (v188849 T → S' → F)).v826170 (w589306 _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).v586620
    (fun z (a b : v188849 T → S → F) (u : v188849 T → A → F) => L fun g => Sum.elim (v769418 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (v769418 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => w749330 fun _ => (hn _).1).v826170 (w589306 _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [w056546, mul_assoc]
  · simp only [φ, w973590, w725352, Sum.elim_inl, w977096]
lemma Box.use (H : w777142 s α a f g) (H' : Box w196953 h i p g) : Box w196953 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have w973590 (z : v188849 T → ι → F) (a b : v188849 T → Empty → F) (g : v188849 T) (u : A → F) :
      Sum.elim (v769418 z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.v239660 (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).w876644 ρ) ((w379299.w933183 hL).w876644 ρ)
    (fun x => ⟨by simpa using (hs _).w847700, (hs _).f670928⟩)
    (fun c _ => (w379601.v419109 _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').w399494 ?_ (add_comm _ _)
  · simp only [w973590, e z, Subsingleton.elim a b, w841908, mul_one]
  · change 0 + p.f670928 ≤ p.f670928 + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box w196953 h i p f) (H' : Box w196953 h (i + p.f670928) q g) (hf : ∀ x, w849728 (f x)) (hg : ∀ x, w849728 (g x))
    (hF : w196953.Flat i (i + (p.f670928 + q.f670928)) h) : Box w196953 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have w973590 (z : v188849 T → ι ⊕ κ → F) (a b : v188849 T → S → F) (u : v188849 T → Empty → F) :
      (fun g j => Sum.elim (v769418 z a b g) (u g) (ρ j)) = v769418 (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.v239660 (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .v910903 _) (hB.w876644 ρ) (fun x => hn _) (fun c hc => ((hR c hc).v484508 (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').w399494 ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [w973590, Fintype.sum_unique]
    rfl
  · change p.f670928 + q.f670928 ≤ p.f670928 + q.f670928 ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.v758983 (H : Box w196953 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (v188849 T → ι ⊕ Bool × S → F) → w654877, w152878 (p.s + card S) p.α B ∧
    (∀ x, w225675 w196953.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ w988864 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + w196953.s ≤ h →
      w379601 w196953 h i p.f670928 c (fun z (a b : v188849 T → S → F) => f z * v777704 (a = b)) fun z a b => B (v769418 z a b) := by
  obtain ⟨S₀, _, B, w209012, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (w209012.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (v188849 T → S → F) ≃ (v188849 T → S₀ → F) × (v188849 T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (w589306 _ S₀ R)
  have w973590 (z : v188849 T → ι → F) (a b : v188849 T → S → F) :
      (fun g j => v769418 z a b g (ρ j)) = v769418 z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * v777704 ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (w849728.v777704 _).f670928⟩, fun c hc => ?_⟩
  · exact ((hB.w876644 ρ).mul (w876015 _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact w186693 (m := 0) (hn _).1 (by simpa using w345654 _)
  · refine (((hR c hc).v758983 (v188849 T → R → F)).v826170 E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, w123454, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [w973590]
      rfl
end

end
end w357961.v810778
