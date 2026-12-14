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
lemma w977468 : card (w779882 η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma w384335 : card (w812906 η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def w238639 (c : w779882 η → Bool ⊕ w613442 → F) (m : w779882 η → v188849 η) (i : w779882 η) : w812906 η := (i.1, w052761 c i, m i)
def w556193 (c : w779882 η → Bool ⊕ w613442 → F) (m : w779882 η → v188849 η) : w812906 η → Option (Bool × Fin η) → F :=
  v481252 (w696799 c) (w238639 c m) fun i => w498584 (w420991 i.2 (lead c Prod.fst i))

lemma w704707 {c : w779882 η → Bool ⊕ w613442 → F} {m : w779882 η → v188849 η} (h : w851305 c Prod.fst m) (i j : w779882 η) (a : w696799 c i)
    (b : w696799 c j) (e : w238639 c m i = w238639 c m j) : i = j := by
  simp only [w238639, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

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
  have hν : ∀ i j, w696799 c i → w696799 c j → w238639 c m i = w238639 c m j → i = j := w704707 hn
  have w431676 : ∀ s, w556193 c m s none = 1 ↔ ∃ i, w696799 c i ∧ w238639 c m i = s := fun s =>
    w030610 (ac := w696799 c) (ν := w238639 c m) (v := fun i => w498584 (w420991 i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, w696799 c i → w556193 c m (w238639 c m i) = w498584 (w420991 i.2 (lead c Prod.fst i)) := fun i a => w178086 hν a
  have hB := w780380 (c := c) (G := v188849 η) (X := v188849 η) (w536022 := v188849 η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : v188849 η))
    (fb := fun g n => w556193 c m (n.2, n.1, g) none) (tb := fun g n t => w556193 c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [w431676]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [w238639, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show w556193 c m (w238639 c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := w976275 (ac := w696799 c) (G := v188849 η) (A := v188849 η) (B := F × v188849 η) (T := v188849 η) (V := V)
    Prod.fst Prod.snd (fun i => (w052761 c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => w556193 c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => w556193 c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [w431676]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [w238639, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show w556193 c m (w238639 c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [w747903 hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((w431676 s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (w238639 c m i) := hC i a
      _ = u (w238639 c m (v804134 c i)) := hM i a
      _ = v (v804134 c i) := (hC _ (w163743 h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((w431676 s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (w238639 c m i) = v i := hu i a
      _ = v (v804134 c i) := hmt i a
      _ = u (w238639 c m (v804134 c i)) := (hu _ (w163743 h a)).symm

variable [Fintype w613442] [Fintype Kv]

lemma w318424 (hc : w311447) (w613442 : Type) [Fintype w613442] (η : ℕ) : ∃ col : (w779882 η → Bool ⊕ w613442 → F) → w779882 η → v188849 η,
    (∀ c, w071100 c → (∀ i, w696799 c i → col c (v804134 c i) = col c i) ∧ w851305 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → w779882 η → Bool ⊕ w613442 → F) (o : (ι → F) → w812906 η → Option (Bool × Fin η) → F),
      (∀ j t, w843220 (c · j t)) → (∀ s t, w843220 (o · s t)) →
      w516496 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card w613442 + η + 1) ^ 5) fun x => v777704 (o x = w556193 (c x) (col (c x)) ∧ w071100 (c x)) := by
  obtain ⟨col, w325299, w591321⟩ := w462007 hc (w779882 η) w613442 (Fin η) (σ := 2 * η) (η := η) w977468.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c w573381 => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(w591321 c _ w573381).1, (w591321 c _ w573381).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have w573381 : ∀ i, w843220 fun y : ι ⊕ Bool × w779882 η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, w843220 fun _ : ι ⊕ Bool × w779882 η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, w843220 f → w843220 fun y : ι ⊕ Bool × w779882 η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := w325299 (ι ⊕ Bool × w779882 η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => w573381 _)
  have h2 := w877971 (ι := ι ⊕ Bool × w779882 η × Fin η) (c := fun y => c fun i => y (.inl i)) (w501155 := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => w573381 _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card w613442 + η + 1)) (by rw [w977468]; omega) hM (by simp; omega)
  have h3 := w278994 (ι := ι ⊕ Bool × w779882 η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => w420991 i.2 (fun t => y (.inr (true, i, t))) r) w804666 (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => w931829 (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => w573381 _) t)
    (fun i r => w547218 (fun _ => hk _) (fun _ => w573381 _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card w613442 + η + 1)) (by rw [w977468, w384335]; omega) hM (by simp; omega)
  have := w243959 (w782360 (w782360 h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = w556193 (c x) (col (c x) Prod.fst) ∧ w071100 (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, w694113⟩
        obtain ⟨hw, w573381⟩ := w113518.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (w591321 (c x) _ w573381).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (w026694 w379227 fun i j a b e => w704707 hn i j a b e).1 w694113, w573381⟩
      · rintro ⟨rfl, e, w573381⟩
        have hn := (w591321 (c x) _ w573381).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, w113518.2 ⟨rfl, w573381⟩⟩, (w026694 w379227 fun i j a b e => w704707 hn i j a b e).2 e⟩
  refine w550935 this ?_
  rw [Fintype.card_prod, Fintype.card_prod, w977468, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card w613442 = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w694113 : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N w694113]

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
  have w573381 : ∀ i, w843220 fun x : w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, w843220 fun _ : w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine w189139 ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact w573381 _

lemma w008213 (hc : w311447) (w613442 Kv : Type) [Fintype w613442] [Fintype Kv] (η : ℕ) :
    ∃ L : (w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F) → w654877,
      w516496 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card w613442 + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, w849728 (L x)) ∧
      ∀ x, w682678 x = ∑ a, L (Sum.elim x a) * ∏ p, w682678 (v704056 (Sum.elim x a) p) := by
  obtain ⟨col, w591321, w325299⟩ := w318424 hc w613442 η
  have w573381 : ∀ i, w843220 fun y : w779882 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w013036 η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => v777704 ((fun s o => y (.inr (s, .inl o))) = w556193 (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ w071100 fun j k => y (.inl (j, .inl k))) *
    v777704 (∀ q : w812906 η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (w849728.v777704 _).mul (w849728.v777704 _), fun x => ?_⟩
  ·
    refine w516496.mono (w516496.mul (w325299 _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => w573381 _) (fun _ _ => w573381 _)) (w624417 fun q : w812906 η × Kv => w722664 (w573381 (.inr (q.1, .inl none)))
        (w573381 (.inr (q.1, .inr q.2))) (w573381 (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, w384335]
    ring_nf
    rfl
  set c : w779882 η → Bool ⊕ w613442 → F := fun j k => x (j, .inl k)
  set v : w779882 η → Kv → F := fun i k => x (i, .inr k)
  rw [w857245]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, v704056, Bool.cond_true, Bool.cond_false, w864253, w781523,
    w123454, Sum.elim_inl, Sum.elim_inr]
  refine (w285766.w963056 (fun q => Sum.elim (w556193 c (col c) q.1) (v481252 (w696799 c) (w238639 c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, w624778⟩, h0⟩, hP⟩
    have w466561 : ∀ s o, a (s, .inl o) = w556193 c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := w591321 c w624778
    simp only [w466561] at hP h0
    obtain ⟨hu, hmt⟩ := (w313095 w624778 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, w624778, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact w466561 s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, w624778, hmt⟩
    obtain ⟨hm, hn⟩ := w591321 c w624778
    obtain ⟨h0, hP⟩ := (w313095 w624778 hm hn v (v481252 (w696799 c) (w238639 c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, w624778⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem w620823 (hc : w311447) (T η : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv]
    (w513829 : card J ≤ 2 ^ (2 * η)) :
    w777142 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card w613442 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card w613442 + η + 1)) (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Q × Bool × v188849 η) (J := Fin 3 × v188849 η) (w613442 := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ w613442) ⊕ Kv) → F) → (Q × Bool × v188849 η) × (Fin 3 × v188849 η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv) = fun x =>
        w034797 (T := T) (Q := Q × Bool × v188849 η) (J := Fin 3 × v188849 η) (w613442 := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [w034797]
    rw [e]
    exact (w777142.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, w649543⟩ := w008213 hc w613442 Kv η
  have h1 := w562442 (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := w779882 η) (w613442 := w613442) (w221716 := w613442) (w513829.trans w977468.ge)
    le_rfl
  have h2 := w852388 (T := T) (Q := Q) (f := w682678 (J := w779882 η) (w613442 := w613442) (Kv := Kv)) (g := w682678) (r := v704056) hL hsg
    (fun p n => w504566 p n) w649543
  have h3 := w562442 (T := T) (Q := Q × Bool × v188849 η) (Kv := Kv) (J := v188849 η ⊕ F × v188849 η) (J' := Fin 3 × v188849 η)
    (w613442 := Fin η) (w221716 := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have w535999 : card (w013036 η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, w384335]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [w535999] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card w613442 + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end w357961.v810778.w092135
