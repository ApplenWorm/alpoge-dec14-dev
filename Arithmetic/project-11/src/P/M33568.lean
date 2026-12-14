module

public import P.M77574
public import P.M88508
public import P.M22786

@[expose] public section

namespace w357961.v810778.v155653
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma w254539 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma w205863 [Val] {T : ℕ} {ι : Type} [Fintype ι] {w196953 : Frame} {h i : ℕ} {p q : w926654} {f : (v188849 T → ι → F) → w654877}
    (H : Box w196953 h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box w196953 h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma w357025 {w779882 : Type} [Fintype w779882] {b : w779882 → ℝ} {act fl : w779882 → ℕ} {S : ℝ} {N w x σ w417231 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * w417231 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ w417231) (w982066 : card w779882 * N ≤ w417231) (hΔ : Δ ≤ w417231 * w)
    (hν : ν ≤ w417231 * w) : ∑ t, b t ≤ 2 * (card w779882 * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ w417231 * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w w982066
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def v034729 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def w481877 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma w649729 (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (w481877 e q v)) = v034729 (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma w603772 {A : Type} [Fintype Q] [Fintype A] (f : (v188849 T × Q → A → F) → w654877) :
    ∑ u : v188849 T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def w488775 {w779882 A w559729 : Type} [Fintype w779882] [Fintype w559729] (fl : Bool × Bool → w559729 → A) (σ : ℕ) (y : w779882 → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma w836188 [Val] [Fintype Q] {w559729 : Type} [Fintype w559729] {s : ℕ} {w859874 : ((X ⊕ A₁) ⊕ A₂ → F) → w654877} (h : w516496 s w859874)
    (e : Q → X → Y) (fl : Bool × Bool → w559729 → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × w559729) ≤ 2 ^ T) :
    w152878 (4 * (10 ^ 5 * (card (Q × w559729) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : v188849 T → Y ⊕ Q × (A₁ ⊕ A₂) → F => v777704 (w488775 fl σ fun (t : v188849 T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : v188849 T × Q, w859874 fun v => x t.1 (w481877 e t.2 v) := by
  refine ((w379299.v227210 fun c : Bool × Bool => w379299.v376620 (w524934 (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × w559729) => x (.inr (p.1, fl c p.2))) (fun _ => .v910903 _) σ hT)).mul
    (w379299.v807956 (w613196 fun q => w609473 h (w481877 e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [w781523, w488775, w254539, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma w478848 [Fintype Q] {J w613442 Kv S : Type} (z : v188849 T → Q × J × ((Bool ⊕ w613442) ⊕ Kv) → F) (a b : v188849 T → Q × S → F) :
    w034797 z * v777704 (a = b) = ∏ t, w682678 (fun j => v704056 (v769418 z a b) t (.inl j)) *
      v777704 (∀ j, v704056 (v769418 z a b) t (.inr (false, j)) = v704056 (v769418 z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, w781523, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (w279204 ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem w278476 [Val] {w196953 : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : w049791} {p' : w926654}
    (HI : w954237 w196953.D i p x w s C) (hF : w196953.Flat i (i + 3) h) (Q J w613442 : Type) [Fintype Q] [Fintype J] [Fintype w613442]
    (hQ : card Q ≤ W) (w513829 : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card w613442 ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.w077896 h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : w196953.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (w381627 : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ w767388 : (v188849 T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → w767388 S) ∧
        Box w196953 h (i + 3) p' fun y : v188849 T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          v777704 (w767388 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * w034797 y) :
    Box w196953 h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := w433119 x w)) := by
  obtain ⟨A₁, A₂, J', w559729, w536022, _, _, _, _, _, F₁, w859874, r, f₁, f₂, nm, w929975, w175595, cF, cN, hL, w452441, hr, E₁, E₂, hnm, w469651⟩ :=
    HI J w613442 N k τ w513829 hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨w767388, hG, hB⟩ := w381627 J' w175595
  choose b hb w490739 using w469651
  have w226095 : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have w525953 : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using w929975.trans (Nat.mul_le_mul_right _ w226095)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ w226095
  have w168114 : card (v188849 T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have w333821 : card (Q × w559729) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans w226095)
  have w043592 : ∀ z, w988864 0 (i + 2) (w859874 z * w682678 (r z)) ∧ w225675 w196953.D (w859874 z * w682678 (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((w452441 z).1.mono (by omega) le_rfl).mul (w849728.v777704 _).f670928, w162205.trans ((mul_le_of_le_one_right
      (w603083 _ _) (w345654 _)).trans ((w452441 z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → w559729 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine w205863 (Box.v239660 (m := m) (e := 3) _ (fun y p => r (fun v => y (w481877 v602423 p.1 v)) p.2) (fun p => (hr p.2).w876644 _)
    (w836188 hL v602423 fl σ (w333821.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine w162205.trans ((mul_le_of_le_one_left (w603083 _ _) (w345654 _)).trans ?_)
    refine (w493967 _ _).trans ((prod_le_prod₀ (fun _ _ => w603083 _ _) fun _ _ => (w452441 _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs w168114).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (w849728.v777704 _).f670928.mul (w988864.v227210 fun _ _ => (w452441 _).1.mono (by omega) (by omega))
  · have hc' : c + card (v188849 T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + w196953.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ w168114).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := w987370 (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono w226095 cs) (hF.v121055 le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [w873192, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) w525953)) hc'
      (w289564 hp (Nat.mul_le_mul_right _ w168114)) fun z => v704056 (v769418 z.1 z.2.1 z.2.2)
    have R₂ := w408337 (T := T) (Q := Q) (c := c) (i := i + 2) (hF.v121055 (by omega) (by omega) le_rfl)
      (fun z a => w859874 (v034729 z a) * w682678 (r (v034729 z a))) (fun z a => nm (v034729 z a)) b (fun _ _ => w043592 _)
      (m' := E * N * w) (by rw [w873192, ZMod.card]; exact Nat.pow_le_pow_right two_pos w525953)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => w995779 _) (fun _ y => w488775 fl σ y)
      (fun z y => w767388 fun t => r (v034729 (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y w236842 w571971 nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => w478848 ..)
        fun z a a' => ?_
      · rw [w237577]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (w279204 ?_) rfl
        rw [w488775, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← w603772]
        refine sum_congr rfl fun u _ => ?_
        simp only [w034797, w649729, prod_mul_distrib, ← w123454, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (w357025 (Δ := w196953.Δ) (ν := card (v188849 T × Q) * card w536022) (fun t => w490739 _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ w168114) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) w571971)
        rw [w254539, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [w254539, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => w236842 c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul w168114 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, w873192, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ w525953) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ w525953)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) w513829)) _

end
end w357961.v810778.v155653
