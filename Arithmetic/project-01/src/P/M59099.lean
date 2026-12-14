module

public import P.M50238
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

variable {w613442 Kv : Type} {η : ℕ}

abbrev w779882 (η : ℕ) := v188849 η × v188849 η
abbrev w812906 (η : ℕ) := v188849 η × F × v188849 η
lemma w977468 : card (w779882 η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma w384335 : card (w812906 η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def w238639 (c : w779882 η → Bool ⊕ w613442 → F) (m : w779882 η → v188849 η) (i : w779882 η) : w812906 η := (i.1, w052761 c i, m i)
def w556193 (c : w779882 η → Bool ⊕ w613442 → F) (m : w779882 η → v188849 η) : w812906 η → Option (Bool × Fin η) → F :=
  v481252 (w696799 c) (w238639 c m) fun i => w498584 (w420991 i.2 (lead c Prod.fst i))

lemma w704707 {c : w779882 η → Bool ⊕ w613442 → F} {m : w779882 η → v188849 η} (h : w851305 c Prod.fst m) (i j : w779882 η) (a : w696799 c i)
    (b : w696799 c j) (e : w238639 c m i = w238639 c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma w313095 {V : Type} [Zero V] {c : w779882 η → Bool ⊕ w613442 → F} {m : w779882 η → v188849 η} (h : w071100 c)
    (hm : ∀ i, w696799 c i → m (v804134 c i) = m i) (hn : w851305 c Prod.fst m) (v : w779882 η → V) (u : w812906 η → V) :
    ((∀ s, w556193 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : v188849 η, w394501 (fun n : v188849 η ⊕ F × v188849 η =>
          Sum.elim (fun _ => 0) (fun n => w556193 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => w556193 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : v188849 η, w394501 (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => w556193 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => w556193 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = v481252 (w696799 c) (w238639 c m) v ∧ ∀ i, w696799 c i → v i = v (v804134 c i) := by
  have fl : ∀ s, w556193 c m s none = 1 ↔ ∃ i, w696799 c i ∧ w238639 c m i = s := w030610 (r := none) fun _ => rfl
  have w156992 : ∀ i, w696799 c i → w556193 c m (w238639 c m i) = w498584 (w420991 i.2 (lead c Prod.fst i)) := fun i a =>
    w178086 (w704707 hn) a
  rw [w780380 h m Prod.fst Prod.fst, w976275 (ac := w696799 c) Prod.fst Prod.snd fun i => (w052761 c i, m i),
    w747903 (w704707 hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (w163743 h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (w163743 h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [w238639, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (w156992 i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [w238639, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (w156992 i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype w613442] [Fintype Kv]

lemma w318424 (hc : w311447) (w613442 : Type) [Fintype w613442] (η : ℕ) : ∃ col : (w779882 η → Bool ⊕ w613442 → F) → w779882 η → v188849 η,
    (∀ c, w071100 c → (∀ i, w696799 c i → col c (v804134 c i) = col c i) ∧ w851305 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → w779882 η → Bool ⊕ w613442 → F) (o : (ι → F) → w812906 η → Option (Bool × Fin η) → F),
      (∀ j t, w843220 (c · j t)) → (∀ s t, w843220 (o · s t)) →
      w516496 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card w613442 + η + 1) ^ 5) fun x => v777704 (o x = w556193 (c x) (col (c x)) ∧ w071100 (c x)) := by
  have w513829 : card (w779882 η) = 2 ^ (2 * η) := w977468
  obtain ⟨col, h1, h2⟩ := w462007 hc (w779882 η) w613442 (Fin η) (σ := 2 * η) (η := η) w513829.le (by omega)
  have h3 := fun c (h : w071100 c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, w843220 fun x : ι ⊕ Bool × w779882 η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .v910903 _
  have w424676 : ∀ j t, w843220 fun x : ι ⊕ Bool × w779882 η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).w876644 Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine w550935 (w243959 (w782360 (w782360 (h1 _ _ (fun _ => Prod.fst) _ w424676 (fun _ _ => .const _) (lb false))
    (w877971 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card w613442 + η + 1)) (w501155 := fun _ => Prod.fst) w424676 (fun _ _ => .const _)
      (lb true) (w977468.le.trans (by omega)) hM (by simp; omega)))
    (w278994 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card w613442 + η + 1))
      (ν := fun x => w238639 (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => w420991 i.2 fun t => x (.inr (true, i, t))) w804666 (fun j => w424676 j (.inl true))
      (fun j => w931829 (fun _ => .const _) (w424676 j _) (lb false j)) (fun j => w547218 (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).w876644 Sum.inl) ((congrArg₂ (· + ·) w977468 w384335).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, w113518]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, w694113⟩
      rw [e1, w026694 w379227 (w704707 (h3 _ h))] at w694113
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [w556193, ← e2] using w694113
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (w026694 w379227 (w704707 (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (w779882 η), w513829, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card w613442 + η + 2 * η + 1) ^ 5 ≤ (3 * (card w613442 + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card w613442 + η + 1) ^ 3 ≤ (card w613442 + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card w613442 + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card w613442 + η + 1) ^ 5 = y, (card w613442 + η + 1) ^ 3 = z, (card w613442 + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev w013036 (η : ℕ) (Kv : Type) := w812906 η × (Option (Bool × Fin η) ⊕ Kv)

def v704056 (x : w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F) (p : Bool × v188849 η) :
    (v188849 η ⊕ F × v188849 η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (w290239 (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (w290239 (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma w504566 (p n) : w843220 fun x : w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F => v704056 x p n := by
  have : Nonempty (w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine w189139 ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .v910903 _ | exact .const _

lemma w008213 (hc : w311447) (w613442 Kv : Type) [Fintype w613442] [Fintype Kv] (η : ℕ) :
    ∃ L : (w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F) → w654877,
      w516496 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card w613442 + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, w849728 (L x)) ∧
      ∀ x, w682678 x = ∑ a, L (Sum.elim x a) * ∏ p, w682678 (v704056 (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := w318424 hc w613442 η
  refine ⟨_, w550935 (w782360 (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .v910903 _) fun _ _ => .v910903 _) (w624417 fun s : w812906 η => w624417 fun k : Kv => w722664
      (.v910903 (.inr (s, .inl none))) (.v910903 (.inr (s, .inr k))) (.v910903 (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [w384335, mul_one]), fun x => w849728.v777704 _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, v704056, Bool.cond_true, Bool.cond_false, w864253, w781523,
    w123454, w857245 x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : w779882 η → Kv → F := fun i k => x (i, .inr k)
  refine (w285766.w963056 (fun p => p.2.elim (w556193 c (col c) p.1) (v481252 (w696799 c) (w238639 c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : w071100 c => w313095 h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem w620823 (hc : w311447) (T η : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv]
    (w513829 : card J ≤ 2 ^ (2 * η)) :
    w777142 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card w613442 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card w613442 + η + 1)) (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Q × Bool × v188849 η) (J := Fin 3 × v188849 η) (w613442 := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, w379299.v807956 w051011,
      fun x => w849728.v227210 fun _ => w849728.v122109, fun p => isEmptyElim p.1.1, fun x => by simp [w034797]⟩
  obtain ⟨L, l1, w079641, w166225⟩ := w008213 hc w613442 Kv η
  have H := ((w562442 (T := T) (Q := Q) (Kv := Kv) (w513829.trans w977468.ge) (le_refl (card w613442))).trans
    (w852388 v704056 l1 w079641 w504566 w166225)).trans
    (w562442 (Q := Q × Bool × v188849 η) (J' := Fin 3 × v188849 η) (w221716 := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card w613442 + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card w613442 + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, w384335]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card w613442 = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end w357961.v810778.w092135
