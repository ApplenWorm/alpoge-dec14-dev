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
  ∃ (S : Type) (_ : Fintype S) (B : (v188849 T → ι ⊕ Bool × S → F) → w654877),
    card S ≤ p.S ∧ w152878 p.s p.α B ∧
    (∀ x, w225675 w196953.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ w988864 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + w196953.s ≤ h →
      w379601 w196953 h i p.f670928 c (fun z (a b : v188849 T → S → F) => f z * v777704 (a = b))
        fun z a b => B (v769418 z a b)

def w777142 (s α a : ℕ) (f : (v188849 T → ι → F) → w654877) (g : (v188849 T → κ → F) → w654877) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (v188849 T → ι ⊕ A → F) → w654877) (r : (ι ⊕ A → F) → κ → F),
    card A ≤ a ∧
    @w152878 Val.v509967 _ _ s α L ∧ (∀ x, w849728 (L x)) ∧ (∀ k, w843220 (r · k)) ∧
    ∀ x, f x = ∑ u : v188849 T → A → F,
      L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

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
def v505362 (W N τ v : ℕ) : Prop :=
  ∀ (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card w613442 ≤ τ → card Kv ≤ v →
    Box w196953 h i p (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
def w450218 (W N b : ℕ) : Prop := ∀ (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card w613442 + card Kv ≤ b →
    Box w196953 h i p (w489190 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
def w839467 (N τ v : ℕ) : Prop := ∀ (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv],
  card J ≤ N → card w613442 ≤ τ → card Kv ≤ v →
    Box w196953 h i p (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv))
end

def w038836 (V : Val) (w196953 : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  w196953.Flat i₀ i₁ h ∧ w196953.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧
    ∃ C₀ C₀' β φ, w448583 (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.v753664 j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ w196953.D

private lemma w926654.v924459 (p q : w926654) :
    p + q = ⟨p.f670928 + q.f670928, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ := rfl

section
variable {s s' α α' a a' : ℕ} {f : (v188849 T → ι → F) → w654877} {g : (v188849 T → κ → F) → w654877}
  {k : (v188849 T → κ' → F) → w654877}
lemma w777142.mono (H : w777142 s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') :
    w777142 s' α' a' f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  letI := Val.v509967
  exact ⟨A, _, L, r, hA.trans h3, hL.mono h1 h2 fun _ _ => rfl, hs, hr, e⟩
lemma w777142.trans (H : w777142 s α a f g) (H' : w777142 s' α' a' g k) :
    w777142 (s + s') (α + α') (a + a') f k := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  letI := Val.v509967
  have hφ : ∀ j, w843220 ((fun y : ι ⊕ A ⊕ A' → F =>
      Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)) · j) := fun
    | .inl j => (hr j).w876644 _
    | .inr b => w843220.v910903 (Sum.inr (Sum.inr b) : ι ⊕ A ⊕ A')
  have hX : ∀ (x : ι → F) (u : A → F) (u' : A' → F),
      Sum.elim x (Sum.elim u u') ∘ Sum.map id .inl = Sum.elim x u := fun x u u' => by
    funext j; rcases j with _ | _ <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun z => L (fun g => z g ∘ Sum.map id .inl) *
      L' fun g => Sum.elim (r (z g ∘ Sum.map id .inl)) ((z g ∘ Sum.inr) ∘ Sum.inr),
    fun y => r' (Sum.elim (r (y ∘ Sum.map id .inl)) ((y ∘ Sum.inr) ∘ Sum.inr)),
    by rw [Fintype.card_sum]; omega, (hL.w876644 _).mul (hL'.comp _ hφ), fun x => (hs _).mul (hs' _),
    fun j => w629388 (hr' j) hφ, fun x => ?_⟩
  rw [e, w237577]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [e', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  simp only [hX, mul_assoc]
  rfl
lemma w777142.comp (r : (ι → F) → κ → F) (hr : ∀ j, w843220 (r · j)) :
    w777142 0 0 0 (fun x => g fun h => r (x h)) g := by
  letI := Val.v509967
  refine ⟨Empty, inferInstance, fun x => ∏ g : v188849 T, (1 : w654877), fun y => r (y ∘ Sum.inl), by simp,
    w379299.v807956 w051011, fun _ => w849728.v227210 fun _ => w849728.v122109, fun k => (hr k).w876644 _, fun x => ?_⟩
  simp [Fintype.sum_unique]
variable [V : Val] [Fintype ι] [Fintype κ] {w196953 : Frame} {h i i₁ : ℕ} {p q : w926654}
private lemma Box.w399494 (H : Box w196953 h i p f) (e : p.Le q) (he : q.f670928 = p.f670928) : Box w196953 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  have hc : p.cm * 2 ^ T ≤ q.cm * 2 ^ T := Nat.mul_le_mul_right _ e.2.1
  exact ⟨S, _, B, hS.trans e.2.2.2.2, hB.mono e.2.2.1 e.2.2.2.1 fun _ _ => rfl, fun x =>
    ⟨(hn x).1.trans (pow_le_pow_right₀ (by norm_num) hc), he ▸ (hn x).2⟩,
    fun c hc' => he ▸ hR c (by omega)⟩
lemma Box.mono (H : Box w196953 h i p f) (e : p.Le q) (hF : w196953.Flat i (i + q.f670928) h) :
    Box w196953 h i q f := by
  have e1 := e.1
  refine Box.w399494 (p := {p with f670928 := q.f670928}) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by dsimp only; omega)⟩,
    fun c hc => ?_⟩
  have hk : q.f670928 = p.f670928 + (q.f670928 - p.f670928) := by omega
  show w379601 w196953 h i q.f670928 c _ _
  rw [hk]
  exact (hR c hc).trans (w379601.v125779 (hF.v121055 (by omega) (by omega) (by omega)) fun z a b => (hn _).2)
lemma Box.congr {f'} (H : Box w196953 h i p f) (e : ∀ x, f' x = f x) : Box w196953 h i p f' := by
  rwa [show f' = f from funext e]
lemma Box.v376620 (H : @w152878 Val.v509967 _ _ s α f) (hf : ∀ x, w849728 (f x)) :
    Box w196953 h i ⟨0, 0, s, α, 0⟩ f := by
  refine ⟨Empty, inferInstance, fun z => f fun g i => z g (.inl i), by simp, (w379299.w933183 H).w876644 _,
    fun x => ⟨by simpa using (hf _).w847700, (hf _).f670928⟩, fun c _ =>
      (w379601.v419109 (fun z (a b : v188849 T → Empty → F) => f z)).congr
        (fun z a b => by simp [Subsingleton.elim a b]) fun _ _ _ => rfl⟩

section
variable {S S' : Type}
private def w163746 : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma w725352 (z : v188849 T → ι → F) (a b : v188849 T → S ⊕ S' → F) (g : v188849 T) :
    v769418 z a b g ∘ w163746 = v769418 z (w589306 _ S S' a).1 (w589306 _ S S' b).1 g := by
  funext j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
omit V in
private lemma w977096 (w : v188849 T → κ → F) (z : v188849 T → ι → F) (a b : v188849 T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => v769418 z a b g (.inr (p.1, .inr p.2))) =
      v769418 w (w589306 _ S S' a).2 (w589306 _ S S' b).2 := by
  funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

lemma Box.v239660 {S A : Type} [Fintype S] [Fintype A] {e m : ℕ}
    (L : (v188849 T → (ι ⊕ Bool × S) ⊕ A → F) → w654877)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, w843220 (r · j)) (hL : w152878 s α L)
    (hn : ∀ x, w225675 w196953.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ w988864 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + w196953.s ≤ h →
      w379601 w196953 h i e c (fun z (a b : v188849 T → S → F) => f z * v777704 (a = b))
      fun z a b => ∑ u : v188849 T → A → F, L (fun g => Sum.elim (v769418 z a b g) (u g)) *
        g fun h => r (Sum.elim (v769418 z a b h) (u h))) (H' : Box w196953 h (i + e) p g) :
    Box w196953 h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS', hB, hn', hR⟩ := H'
  have hφ : ∀ j, w843220 ((fun y : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F =>
      Sum.elim (r (y ∘ Sum.map w163746 id)) fun q : Bool × S' => y (.inl (.inr (q.1, .inr q.2))))
        · j) := fun
    | .inl j => (hr j).w876644 _
    | .inr q => w843220.v910903 (Sum.inl (.inr (q.1, .inr q.2)) : (ι ⊕ Bool × (S ⊕ S')) ⊕ A)
  have e1 : (m + card A + p.cm) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T + p.cm * 2 ^ T := by ring
  have e2 : (m + card A) * 2 ^ T = m * 2 ^ T + card A * 2 ^ T := by ring
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : v188849 T → A → F,
      L (fun g => Sum.elim (x g) (u g) ∘ Sum.map w163746 id) *
      B fun g => Sum.elim (r (Sum.elim (x g) (u g) ∘ Sum.map w163746 id))
        fun q => x g (.inr (q.1, .inr q.2)),
    by simp only [w926654.v924459, Fintype.card_sum]; omega,
    ((hL.w876644 _).mul (hB.comp _ hφ)).v078602.mono (by simp only [w926654.v924459]; omega)
      (by simp only [w926654.v924459]; omega) fun _ _ => rfl,
    fun x => ⟨?_, w988864.v078602 fun u _ => ((hn _).2.mono le_rfl (by simp only [w926654.v924459]; omega)).mul
      ((hn' _).2.mono le_rfl (by simp only [w926654.v924459]; omega))⟩, fun c hc => ?_⟩
  · refine (w645316 _ _).trans ((w749330 (m := m + p.cm) fun u =>
      (w186693 (hn _).1 (hn' _).1).trans_eq (by rw [add_mul])).trans_eq ?_)
    simp only [w926654.v924459]
    rw [Nat.add_right_comm m]
  have hc' : c + (m + card A + p.cm) * 2 ^ T + w196953.s ≤ h := by simpa only [w926654.v924459] using hc
  have h1 := ((H c (by omega)).v758983 (v188849 T → S' → F)).v826170 (w589306 (v188849 T) S S')
  have h2 := ((hR (c + (m + card A) * 2 ^ T) (by omega)).v586620
    (fun z (a b : v188849 T → S → F) (u : v188849 T → A → F) => L fun g => Sum.elim (v769418 z a b g) (u g))
    (fun z a b u g => r (Sum.elim (v769418 z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => w749330 fun _ => (hn _).1).v826170 (w589306 (v188849 T) S S')
  refine (h1.trans (h2.congr (fun z a b => by simp only [Finset.sum_mul, mul_assoc])
    fun _ _ _ => rfl)).congr
    (fun z a b => by rw [w056546, mul_assoc]) fun z a b => ?_
  have hX : ∀ g (u : A → F), Sum.elim (v769418 z a b g) u ∘ Sum.map w163746 id =
      Sum.elim (v769418 z (w589306 _ S S' a).1 (w589306 _ S S' b).1 g) u := fun g u => by
    funext j; rcases j with (_ | ⟨_ | _, _⟩) | _ <;> rfl
  simp only [hX]
  rfl
lemma Box.use (H : w777142 s α a f g) (H' : Box w196953 h i p g) :
    Box w196953 h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine Box.w399494 (Box.v239660 (S := Empty) (e := 0) (m := 0)
    (fun x => L fun g => x g ∘ Sum.map Sum.inl id)
    (fun y => r (y ∘ Sum.map Sum.inl id)) (fun j => (hr j).w876644 _) ((w379299.w933183 hL).w876644 _)
    (fun x => ⟨by simpa using (hs _).w847700, (hs _).f670928⟩)
    (fun c _ => (w379601.v419109 _).congr (fun z a b => ?_) fun _ _ _ => rfl) H') ?_ ?_
  · have hX : ∀ g (u : A → F), Sum.elim (v769418 z a b g) u ∘ Sum.map Sum.inl id = Sum.elim (z g) u :=
        fun g u => by
      funext j; rcases j with _ | _ <;> rfl
    simp only [hX]
    rw [e, Subsingleton.elim a b]
    simp
  · simp only [w926654.Le, w926654.v924459, Fintype.card_empty]; omega
  · simp only [w926654.v924459]; omega
lemma Box.both (H : Box w196953 h i p f) (H' : Box w196953 h (i + p.f670928) q g) (hf : ∀ x, w849728 (f x))
    (hg : ∀ x, w849728 (g x)) (hF : w196953.Flat i (i + (p.f670928 + q.f670928)) h) :
    Box w196953 h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  refine Box.w399494 (Box.v239660 (A := Empty) (S := S) (e := p.f670928) (m := p.cm)
    (fun x => B fun g => (x g ∘ Sum.inl) ∘ Sum.map Sum.inl id) (fun y k => y (.inl (.inl (.inr k))))
    (fun k => w843220.v910903 _) (hB.w876644 _) (fun x => hn _)
    (fun c hc => ((hR c hc).v484508 (fun z g i => z g (.inl i))
      (M := fun z => g fun g' k => z g' (.inr k))
      fun _ => hg _).congr (fun z a b => ?_) fun z a b => ?_) H') ?_ ?_
  all_goals first
    | (simp only [v810778.both]; exact mul_right_comm _ _ _)
    | (simp only [w926654.Le, w926654.v924459, Fintype.card_empty]; omega)
    | (simp only [w926654.v924459]; done)
    | (rw [Fintype.sum_unique]; congr 2; funext g j; rcases j with _ | _ <;> rfl)
lemma Box.v758983 (H : Box w196953 h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (v188849 T → ι ⊕ Bool × S → F) → w654877, w152878 (p.s + card S) p.α B ∧
    (∀ x, w225675 w196953.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ w988864 0 (i + p.f670928) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + w196953.s ≤ h →
      w379601 w196953 h i p.f670928 c (fun z (a b : v188849 T → S → F) => f z * v777704 (a = b))
        fun z a b => B (v769418 z a b) := by
  obtain ⟨S₀, _, B, w209012, hB, hn, hR⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (w209012.trans hS)
  let E : (v188849 T → S → F) ≃ (v188849 T → S₀ → F) × (v188849 T → {s // s ∉ Set.range em} → F) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowCongr ((Equiv.sumCongr em.toEquivRange
      (Equiv.refl _)).trans (Equiv.sumCompl _)).symm (Equiv.refl F)).trans (w589306 _ _ _)
  refine ⟨fun x => B (fun g => x g ∘ Sum.map id (Prod.map id em)) *
      v777704 ((fun g (s : {s // s ∉ Set.range em}) => x g (.inr (false, s.1))) =
        fun g s => x g (.inr (true, s.1))),
    ((hB.w876644 _).mul (w876015 _ _)).mono
      (by have := Fintype.card_subtype_le (· ∉ Set.range em); omega) le_rfl fun _ _ => rfl,
    fun x => ⟨(w186693 (hn _).1 ((w345654 _).trans_eq (pow_zero (2 : ℝ)).symm)).trans_eq
      (by rw [add_zero]), (hn _).2.mul (w849728.v777704 _).f670928⟩,
    fun c hc => (((hR c hc).v758983 (v188849 T → {s // s ∉ Set.range em} → F)).v826170 E).congr
      (fun z a b => ?_) fun z a b => ?_⟩
  · simp only [E, Equiv.trans_apply]
    rw [mul_assoc, ← w056546, EmbeddingLike.apply_eq_iff_eq]
  · dsimp only
    congr 2
    funext g j; rcases j with _ | ⟨_ | _, _⟩ <;> rfl
end

end
end w357961.v810778
