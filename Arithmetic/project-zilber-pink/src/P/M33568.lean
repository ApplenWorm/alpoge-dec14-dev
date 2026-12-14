module
public import P.M77574
public import P.M88508
public import P.M22786
import P.M03968

@[expose] public section

namespace w357961.v810778.v155653
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma w254539 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma w205863 [Val] {T : ℕ} {ι : Type} [Fintype ι] {w196953 : Frame} {h i : ℕ} {p q : w926654} {f : (v188849 T → ι → F) → w654877}
    (H : Box w196953 h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box w196953 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, w379299.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma w357025 {w779882 : Type} [Fintype w779882] {b : w779882 → ℝ} {act fl : w779882 → ℕ} {S : ℝ} {N w x σ w417231 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * w417231 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ w417231) (w982066 : card w779882 * N ≤ w417231) (hΔ : Δ ≤ w417231 * w)
    (hν : ν ≤ w417231 * w) : ∑ t, b t ≤ 2 * (card w779882 * S - Δ - ν) := by
  have w640850 : (64 * w417231 : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have w737348 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ w417231 := by exact_mod_cast hσ
  have w205140 : (card w779882 * N : ℝ) ≤ w417231 := by exact_mod_cast w982066
  have w870431 : (Δ : ℝ) ≤ w417231 * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ w417231 * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card w779882 * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left w640850 hw, mul_le_mul_of_nonneg_left w737348 (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right w205140 hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def v034729 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def w481877 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma w649729 (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (w481877 e q v)) = v034729 (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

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
  have hb : w379299 (card (Bool × Bool) * (10 ^ 5 * (card (Q × w559729) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : v188849 T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, v777704 (∑ g, wt (fun k : Q × w559729 => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    w379299.v227210 fun c => w379299.v376620 (w524934 (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : w379299 (card Q * s) 0 fun (_ : Unit) (x : v188849 T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, w859874 fun v => x g (w481877 e q v) := w379299.v807956 (w613196 fun q => w609473 h (w481877 e q))
  refine w379299.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [w488775, ← w781523 (K := w654877)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => w279204 (K := w654877) ?_
    simp only [Fintype.sum_prod_type, w254539]
  · exact (Fintype.prod_prod_type fun t : v188849 T × Q => w859874 fun v => x t.1 (w481877 e t.2 v)).symm

lemma w478848 [Fintype Q] {J w613442 Kv S : Type} (z : v188849 T → Q × J × ((Bool ⊕ w613442) ⊕ Kv) → F) (a b : v188849 T → Q × S → F) :
    w034797 z * v777704 (a = b) = ∏ t, w682678 (fun j => v704056 (v769418 z a b) t (.inl j)) *
      v777704 (∀ j, v704056 (v769418 z a b) t (.inr (false, j)) = v704056 (v769418 z a b) t (.inr (true, j))) := by
  simp only [w034797, v704056, v769418, v602423, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, w781523]
  congr 1
  exact w279204 ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma w801076 (P : Prop) {lo hi : ℕ} : w988864 lo hi (v777704 P : w654877) := by
  unfold v777704; split_ifs
  · simpa using w988864.v456241 (lo := lo) (hi := hi) 1
  · exact w988864.v665726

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
  obtain ⟨A₁, A₂, J', w559729, w536022, _, _, _, _, _, F₁, w859874, r, f₁, f₂, nm, hA, hJ', w948087, w194011, w528673, hLc, hr, w926895, E2, hnm, w469651⟩ :=
    HI J w613442 N k τ w513829 hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨w767388, w864562, hB⟩ := w381627 J' hJ'
  choose w128421 w917417 hbb' using w469651
  have w086498 : card (v188849 T) = 2 ^ T := by simp
  have w929975 : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have w809109 : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card w559729 ≤ W * (E * N) := Nat.mul_le_mul hQ (w948087.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → w559729 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have w276613 := w836188 (T := T) w528673 (v602423 (Q := Q) (Λ := J × ((Bool ⊕ w613442) ⊕ w433119 x w)) (S := J × w433119 x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ w219224 : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.w843220
      fun v : ((Q × J × ((Bool ⊕ w613442) ⊕ w433119 x w) ⊕ Bool × Q × J × w433119 x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (w481877 v602423 w219224.1 u)) w219224.2 := fun w219224 => by
    obtain ⟨i₀, φ, hφ⟩ := hr w219224.2
    exact ⟨w481877 v602423 w219224.1 i₀, φ, fun v => hφ _⟩
  have H := Box.v239660 (f := w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := w433119 x w)) (e := 3) (m := m) _ _ hr' w276613
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) w513829)
    refine w205863 H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨v518328.w406323.trans ((v518328.w536514 fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (w801076 _).mul (w988864.v227210 fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, w086498, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (w809109.trans hm')
  · intro c hc
    have w009678 : c + card (v188849 T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + w196953.s ≤ h := by
      have : card (v188849 T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, w086498, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have w326621 : C * N * w ≤ E * N * w := by gcongr
    have w678882 := w987370 (Z := v188849 T → Q × (J × ((Bool ⊕ w613442) ⊕ w433119 x w)) → F) (w292459 := v188849 T → Q × (J × w433119 x w) → F)
      (w779882 := v188849 T × Q) (m' := E * N * w) (σ := σ)
      (w926895.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.v121055 le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) w009678
      (w289564 hp (by rw [Fintype.card_prod, w086498]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => v704056 (v769418 q.1 q.2.1 q.2.2) t
    have hc3 : c + card (v188849 T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (v188849 T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, w086498, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → w654877, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let w161820 : (v188849 T × Q → v936915 J w613442 x w → F) → (v188849 T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      w767388 fun rr => r (v034729 (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : v188849 T × Q → v936915 J w613442 x w → F) (a : v188849 T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (v034729 (z t) (a t)) = nm (v034729 (z' t) (a' t))) → (w488775 fl σ a → w488775 fl σ a') ∧ (w161820 z' a' → w161820 z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : v188849 T × Q × J' => r (v034729 (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (v034729 (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show w767388 _
      rw [e]
      exact hg
    refine w379601.trans (k := 2) (k' := 1) (w379601.congr w678882 (fun z a b => ?_) (fun z a b => ?_))
      (w379601.congr (w408337 (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.v121055 (by omega) (by omega) le_rfl) (fun z a => w859874 (v034729 z a) * w682678 (r (v034729 z a))) (fun z a => nm (v034729 z a)) w128421
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (w801076 _),
          by rw [mul_comm]; exact v518328.w406323.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact w917417 ν c) (fun _ y => w488775 fl σ y) w161820 hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact w478848 z a b
    · rw [w237577]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine w279204 (K := w654877) ?_
      simp only [w488775, w279984, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a w700477 hg w736210
      have w062766 : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := w357025 (w779882 := v188849 T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (w417231 := 2 ^ T * W * N) (Δ := w196953.Δ) (ν := card (v188849 T × Q) * card w536022)
        (b := fun t => w128421 (nm (v034729 (z t) (a t))) false + w128421 (nm (v034729 (z t) (a t))) true)
        (act := fun t => wt fun j => r (v034729 (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (w736210 t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, w086498]
        push_cast
        ring
      · have := lt_of_not_ge (mt (w864562 _) hg)
        simp only [w254539] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := w700477 (false, false)
        have h2 := w700477 (false, true)
        have h3 := w700477 (true, false)
        have h4 := w700477 (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, w086498]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, w086498, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (w194011.trans w062766)
    · rw [← w603772]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, v704056 (v769418 z a b) t = fun v => v769418 z a b t.1 (v602423 t.2 v) := fun _ => rfl
      simp only [w649729, w034797, hi, w161820, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← w123454]
      ring

end
end w357961.v810778.v155653
