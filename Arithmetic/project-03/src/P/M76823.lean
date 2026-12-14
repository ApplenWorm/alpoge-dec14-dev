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

lemma w148391 : card (w506622 T η) = 2 ^ T * 2 ^ η := by simp
lemma w870167 : card (w581521 T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace w207321
variable (G : w207321 T η) {m : (ι → F) → w506622 T η → v188849 η}
lemma w006424 (hm : ∀ i t, w843220 (m · i t)) (s i t) : w843220 fun x => G.w573943 s (m x) i t :=
  (hm i t).map (· + G.v804236 s i.1 t)
lemma w133611 [Nonempty ι] (hm : ∀ i t, w843220 (m · i t)) (i t) : w843220 fun x => G.mid (m x) i t := by
  simp only [w261560]
  exact w843220.v740925 (fun _ => hm i _) fun _ => .const _

def v224196 (col : (w506622 T η → v188849 T) → w506622 T η → v188849 η) (s : Bool) : w506622 T η → v188849 η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma w592482 (hc : w311447) (w613442 : Type) [Fintype w613442] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (w506622 T η → Bool ⊕ w613442 → F) → Bool → w506622 T η → v188849 η, (∀ c, w071100 c → G.v364617 c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → w506622 T η → Bool ⊕ w613442 → F) (o : (ι → F) → Bool → w581521 T η → Option (Bool × Fin η) → F),
      (∀ j t, w843220 (c · j t)) → (∀ s p t, w843220 (o · s p t)) →
      w516496 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card w613442 + T) ^ 5) fun x => v777704 (o x = G.w556193 (c x) (m (c x)) ∧ w071100 (c x)) := by
  have w513829 : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := w462007 hc (w506622 T η) w613442 (Fin T) (σ := 2 * T) (η := η) (w148391.trans_le w513829) (by omega)
  have ok : ∀ c, w071100 c → G.v364617 c (G.v224196 (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (w552550 n0)]
  refine ⟨fun c => G.v224196 (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × w506622 T η × Fin η
  have lb : ∀ b j t, w843220 fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .v910903 _
  have w424676 : ∀ j t, w843220 fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).w876644 Sum.inl
  let m : (ι ⊕ B → F) → Bool → w506622 T η → v188849 η := fun x s j t => x (.inr (some s, j, t))
  have w222901 : ∀ s j t, w843220 fun x => G.v073241 (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.w133611 (lb _) j t]
  have lp : ∀ (s : Bool) (j : w506622 T η) t, w843220 fun x => cond s (G.w573943 false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.w006424 (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine w550935 (w243959 (w782360 (w782360
    (w624417 fun s : Bool => h1 _ _ (fun x => G.v073241 (m x) s) (fun x => m x s) w424676 (w222901 s) (lb (some s)))
    (w877971 (b := 10 * (card w613442 + T)) (w501155 := fun x => G.w573943 true (m x true)) w424676 (G.w006424 (lb _) _)
      (lb none) (w148391.le.trans (by omega)) hM (by simp; omega)))
    (w624417 fun s : Bool => w278994 (b := 10 * (card w613442 + T)) (ν := fun x => G.w238639 (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => w420991 (cond s (G.w573943 false (m x false) i) i.2) fun t => x (.inr (none, i, t))) w804666
      (fun j => w424676 j (.inl true)) (fun j => w931829 (w222901 s j) (w424676 j _) (G.w006424 (lb _) s j))
      (fun j => w547218 (lp s j) (lb none j)) (fun p t => (lo s p t).w876644 Sum.inl)
      ((congrArg₂ (· + ·) w148391 w870167).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.w573943 true (G.v224196 (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.v224196 (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, w113518]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, w694113⟩
      have e : m (Sum.elim x b) = G.v224196 (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 w694113
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [w556193, ← e2] using (w026694 w379227 ((ok _ h).w704707 s)).1 (w694113 s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (w026694 w379227 ((ok _ h).w704707 s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (w506622 T η), w148391, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card w613442 + T + 2 * T + 1) ^ 5 ≤ (4 * (card w613442 + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card w613442 + T) ^ 3 ≤ (card w613442 + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card w613442 + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card w613442 + T) ^ 5 = y, (card w613442 + T) ^ 3 = z, (card w613442 + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end w207321

end
end w357961.v810778.w092135
