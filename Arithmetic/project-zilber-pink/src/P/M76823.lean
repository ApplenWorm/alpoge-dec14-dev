module
public import P.M35346
public import P.M48178

@[expose] public section

namespace w357961.v810778.w092135
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {T η : ℕ} {ι w613442 Kv : Type}

lemma w148391 : card (w506622 T η) = 2 ^ T * 2 ^ η := by
  simp
lemma w870167 : card (w581521 T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma w695412 {ι B : Type} {f : (ι → F) → F} (h : w843220 f) : w843220 fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma w639882 {ι B : Type} (b : B) : w843220 fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma w102521 {ι : Type} [Nonempty ι] (a : F) : w843220 fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace w207321
variable (G : w207321 T η) {m : (ι → F) → w506622 T η → v188849 η}
lemma w006424 (hm : ∀ i t, w843220 (m · i t)) (s i t) : w843220 fun x => G.w573943 s (m x) i t :=
  (hm i t).map (· + G.v804236 s i.1 t)
lemma w133611 [Nonempty ι] (hm : ∀ i t, w843220 (m · i t)) (i t) : w843220 fun x => G.mid (m x) i t := by
  simp only [w261560]
  exact w843220.v740925 (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def v224196 (col : (w506622 T η → v188849 T) → w506622 T η → v188849 η) (s : Bool) : w506622 T η → v188849 η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma w592482 (hc : w311447) (w613442 : Type) [Fintype w613442] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (w506622 T η → Bool ⊕ w613442 → F) → Bool → w506622 T η → v188849 η, (∀ c, w071100 c → G.v364617 c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → w506622 T η → Bool ⊕ w613442 → F) (o : (ι → F) → Bool → w581521 T η → Option (Bool × Fin η) → F),
      (∀ j t, w843220 (c · j t)) → (∀ s p t, w843220 (o · s p t)) →
      w516496 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card w613442 + T) ^ 5) fun x => v777704 (o x = G.w556193 (c x) (m (c x)) ∧ w071100 (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := w462007 hc (w506622 T η) w613442 (Fin T) (σ := 2 * T) (η := η)
    (by rw [w148391, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have w112801 : ∀ c, w071100 c → G.v364617 c (G.v224196 (col c)) := by
    intro c w573381
    have h0 : w851305 c Prod.fst (col c Prod.fst) :=
      (hcol c _ w573381).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ w573381).1 i a
    · exact (hcol c _ w573381).1 i a
    · exact h0
    · exact (hcol c _ w573381).2 _ (G.w552550 h0)
  refine ⟨fun c => G.v224196 (col c), w112801, ?_⟩
  intro ι c o w005232 w499379
  have : Nonempty ι := let ⟨i, _⟩ := w005232 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × w506622 T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.w573943 true (G.v224196 (col (c x)) true)) b.2.1 b.2.2) fun s => G.v224196 (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, w843220 fun y : ι ⊕ (Option Bool × w506622 T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => w695412 (w005232 j t)
  have hm : ∀ s i t, w843220 fun y : ι ⊕ (Option Bool × w506622 T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => w639882 _
  have hsrc : ∀ s j t, w843220 fun y : ι ⊕ (Option Bool × w506622 T η × Fin η) → F =>
      G.v073241 (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact w102521 _
    · exact G.w133611 (m := fun (y : ι ⊕ (Option Bool × w506622 T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have w235722 : ∀ s i t, w843220 fun y : ι ⊕ (Option Bool × w506622 T η × Fin η) → F =>
      G.w573943 s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.w006424 (m := fun (y : ι ⊕ (Option Bool × w506622 T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := w624417 (ι := (ι ⊕ (Option Bool × w506622 T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × w506622 T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.v073241 (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := w877971 (ι := (ι ⊕ (Option Bool × w506622 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card w613442 + T))
    (c := fun y => c fun i => y (.inl i)) (w501155 := fun y => G.w573943 true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (w235722 true) (fun i t => w639882 _)
    (by rw [w148391]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have w478572 := w624417 (ι := (ι ⊕ (Option Bool × w506622 T η × Fin η))) (J := Bool) fun s => w278994 (ι := (ι ⊕ (Option Bool × w506622 T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card w613442 + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.w238639 (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => w420991 (cond s (G.w573943 false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    w804666 (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => w931829 (hsrc s i) (hc' i _) (w235722 s i))
    (fun i r => w547218 (fun t => by cases s; exacts [w102521 _, w235722 false i t]) (fun t => w639882 _) r)
    (fun p t => w695412 (w499379 s p t)) (le_of_eq (by rw [w148391, w870167]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := w243959 (q := fun x => o x = G.w556193 (c x) (G.v224196 (col (c x))) ∧ w071100 (c x)) (H1.v873474 (H2.v873474 w478572)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card w613442 + T + 2 * T + 1 ≤ 4 * (card w613442 + T) := by omega
    have h5 : (card w613442 + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card w613442 + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card w613442 + T) ^ 3 ≤ (card w613442 + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card w613442 + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card w613442 + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have w531508 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at w531508 a3 a1 ⊢
    generalize (card w613442 + T + 2 * T + 1) ^ 5 = Z at w531508 ⊢
    generalize (card w613442 + T) ^ 5 = X at w531508 a3 a1 ⊢
    generalize (card w613442 + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, w760782, w890153⟩
    obtain ⟨hw, w573381⟩ := w113518.1 w760782
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.v224196 (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.v224196 (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.w573943 true (G.v224196 (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.w573943 true (G.v224196 (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, w573381⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := w890153 s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (w026694 w379227 fun i j a a' e => (w112801 _ w573381).w704707 s i j a a' e).1 hs
  · rintro ⟨rfl, ho, w573381⟩
    refine ⟨fun s => by cases s <;> rfl, w113518.2 ⟨rfl, w573381⟩, fun s => ?_⟩
    refine (w026694 w379227 fun i j a a' e => (w112801 _ w573381).w704707 s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
