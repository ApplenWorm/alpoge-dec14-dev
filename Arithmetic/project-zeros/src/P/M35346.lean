module
public import P.M50238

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

structure w207321 (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma w608066 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (w207321 T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev w506622 (T η : ℕ) := v188849 T × v188849 η
abbrev w581521 (T η : ℕ) := v188849 T × F × v188849 η
def v775217 {η : ℕ} (n : F × v188849 η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma w626759 {η : ℕ} : Function.Injective (v775217 (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma w049747 {T : ℕ} (a b : v188849 T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

namespace w207321
variable {T η : ℕ} {w613442 : Type} (G : w207321 T η)

def v156606 (s : Bool) (d : v188849 η) : v188849 T := fun t => if G.H t = s then d (G.φ t) else 0
def v804236 (s : Bool) (g : v188849 T) : v188849 η := v481252 (G.H · = s) G.φ g
def w573943 (s : Bool) (m : w506622 T η → v188849 η) (i : w506622 T η) : v188849 η := m i + G.v804236 s i.1
def mid (m : w506622 T η → v188849 η) (i : w506622 T η) : v188849 T := i.1 + G.v156606 false (G.w573943 false m i)
def v073241 (m : Bool → w506622 T η → v188849 η) (s : Bool) (i : w506622 T η) : v188849 T := cond s (G.mid (m false) i) i.1
def v853596 (m : Bool → w506622 T η → v188849 η) (s : Bool) (i : w506622 T η) : v188849 T := G.v073241 m s i + G.v156606 s (G.w573943 s (m s) i)
def w238639 (c : w506622 T η → Bool ⊕ w613442 → F) (m : Bool → w506622 T η → v188849 η) (s : Bool) (i : w506622 T η) : w581521 T η :=
  (G.v073241 m s i, w052761 c i, G.w573943 s (m s) i)
def w556193 (c : w506622 T η → Bool ⊕ w613442 → F) (m : Bool → w506622 T η → v188849 η) (s : Bool) : w581521 T η → Option (Bool × Fin η) → F :=
  v481252 (w696799 c) (G.w238639 c m s) fun i =>
    w498584 (w420991 (cond s (G.w573943 false (m false) i) i.2) (lead c (G.w573943 true (m true)) i))
def w686044 {V : Type} (s : Bool) (u : w581521 T η → V) (g : v188849 T) (n : F × v188849 η) : V := u (g + G.v156606 s n.2, n)

variable {G} {c : w506622 T η → Bool ⊕ w613442 → F} {m : Bool → w506622 T η → v188849 η}

lemma w585962 {s : Bool} {t : Fin T} (h : G.H t = s) (g : v188849 T) : G.v804236 s g (G.φ t) = g t :=
  w178086 (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma w257741 {s : Bool} {g g' : v188849 T} (h : ∀ t, G.H t = s → g t = g' t) : G.v804236 s g = G.v804236 s g' := by
  funext d; unfold v804236 v481252; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma w261560 (m : w506622 T η → v188849 η) (i : w506622 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, v156606, w573943, Pi.add_apply]
  split_ifs with h
  · rw [w585962 h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma w325158 (i : w506622 T η) (t : Fin T) : G.v853596 m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.v156606 true (G.w573943 true (m true) i) t = _
  rw [w261560]
  cases hH : G.H t
  · simp [v156606, hH]
  · simp only [v156606, hH, w573943, Pi.add_apply, w585962 hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma w259607 {V : Type} (s : Bool) (u : w581521 T η → V) (i : w506622 T η) :
    G.w686044 s u (G.v853596 m s i) (w052761 c i, G.w573943 s (m s) i) = u (G.w238639 c m s i) := by
  simp only [w686044, v853596, w238639, w049747]
lemma w383437 (s : Bool) (i : w506622 T η) (g : v188849 T) (n : F × v188849 η) : G.w238639 c m s i = (g + G.v156606 s n.2, n) ↔
    G.v853596 m s i = g ∧ (w052761 c i, G.w573943 s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (w052761 c i, G.w573943 s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.v073241 m s i = g + G.v156606 s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [v853596, h1, w049747]
  · rintro ⟨rfl, rfl⟩
    simp only [w238639, v853596, w049747]

lemma w552550 {m : w506622 T η → v188849 η} (h : w851305 c Prod.fst m) : w851305 c (G.mid m) (G.w573943 false m) := by
  intro i j a b e1 e2 w694113
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [w694113] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold w573943 at w694113; rw [h1] at w694113; exact add_right_cancel w694113

structure v364617 (G : w207321 T η) (c : w506622 T η → Bool ⊕ w613442 → F) (m : Bool → w506622 T η → v188849 η) : Prop where
  w762674 : ∀ s i, w696799 c i → m s (v804134 c i) = m s i
  names : ∀ s, w851305 c (G.v073241 m s) (m s)

lemma v364617.w704707 (h : G.v364617 c m) (s : Bool) (i j : w506622 T η) (a : w696799 c i) (b : w696799 c j)
    (e : G.w238639 c m s i = G.w238639 c m s j) : i = j := by
  simp only [w238639, Prod.mk.injEq] at e
  obtain ⟨e1, e2, w694113⟩ := e
  have hp : G.v804236 s i.1 = G.v804236 s j.1 := w257741 fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [v073241, w261560, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold w573943 at w694113; rw [hp] at w694113; exact add_right_cancel w694113

lemma w024891 {V : Type} [Zero V] (h : w071100 c) (ok : G.v364617 c m) (v : w506622 T η → V) (u : Bool → w581521 T η → V) :
    ((∀ s p, G.w556193 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, w394501 (fun n => Sum.elim (fun n : F × v188849 η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.w556193 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim v775217 fun n => v775217 (0, fun t => G.w556193 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, w394501 (fun n => Sum.elim (fun n => G.w686044 false (G.w556193 c m false) g n none)
          (fun n => G.w556193 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim v775217 fun n => v775217 (n.1, fun t => G.w556193 c m true (g, n) (some (false, t))))
        (Sum.elim (G.w686044 false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, w394501 (fun n : (F × v188849 η) ⊕ F × v188849 η =>
          Sum.elim (fun _ => 0) (fun n => G.w686044 true (G.w556193 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim v775217 fun n => v775217 (0, fun t => G.w686044 true (G.w556193 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.w686044 true (u true) g))) ↔
    (∀ s, u s = v481252 (w696799 c) (G.w238639 c m s) v) ∧ ∀ i, w696799 c i → v i = v (v804134 c i) := by
  have fl : ∀ s p, G.w556193 c m s p none = 1 ↔ ∃ i, w696799 c i ∧ G.w238639 c m s i = p := fun s p => by
    unfold w207321.w556193; exact w030610 (v := fun i => w498584 (w420991 (cond s (G.w573943 false (m false) i) i.2)
      (lead c (G.w573943 true (m true)) i))) (fun i => rfl) p
  have w156992 : ∀ s i, w696799 c i → G.w556193 c m s (G.w238639 c m s i) =
      w498584 (w420991 (cond s (G.w573943 false (m false) i) i.2) (lead c (G.w573943 true (m true)) i)) := fun s i a => by
    unfold w207321.w556193; exact w178086 (fun i j a b e => ok.w704707 s i j a b e) a
  have fr : ∀ s g n, G.w686044 s (G.w556193 c m s) g n none = 1 ↔
      ∃ i, w696799 c i ∧ G.v853596 m s i = g ∧ (w052761 c i, G.w573943 s (m s) i) = n := fun s g n => by
    show G.w556193 c m s (g + G.v156606 s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [w383437]
  have fs : ∀ s g n, G.w556193 c m s (g, n) none = 1 ↔
      ∃ i, w696799 c i ∧ G.v073241 m s i = g ∧ (w052761 c i, G.w573943 s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [w238639, Prod.mk.injEq]
  have det : ∀ s i j, w696799 c i → w696799 c j → G.v853596 m s i = G.v853596 m s j → w052761 c i = w052761 c j →
      G.w573943 s (m s) i = G.w573943 s (m s) j → i = j := fun s i j a b e1 e2 w694113 => ok.w704707 s i j a b <| by
    have hj : G.w238639 c m s j = (G.v853596 m s j + G.v156606 s (G.w573943 s (m s) j), (w052761 c j, G.w573943 s (m s) j)) :=
      (w383437 s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (w383437 s i _ (w052761 c j, G.w573943 s (m s) j)).2 ⟨e1, by rw [e2, w694113]⟩
  have mvs : ∀ s, u s = v481252 (w696799 c) (G.w238639 c m s) v ↔ (∀ i, w696799 c i → u s (G.w238639 c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, w696799 c i ∧ G.w238639 c m s i = p) → u s p = 0 := fun s =>
    w747903 (fun i j a b e => ok.w704707 s i j a b e)
  have w575353 : ∀ i, G.w686044 false (u false) (G.v853596 m false i) (w052761 c i, G.w573943 false (m false) i) =
      u false (G.w238639 c m false i) := fun i => w259607 false (u false) i
  have r1 : ∀ i, G.w686044 true (u true) (G.v853596 m true i) (w052761 c i, G.w573943 true (m true) i) =
      u true (G.w238639 c m true i) := fun i => w259607 true (u true) i
  have hB := w976275 (ac := w696799 c) Prod.fst (fun i : w506622 T η => ((0 : F), i.2))
    (fun i => (w052761 c i, G.w573943 false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.w556193 c m false (g, n) none)
    (ta := fun _ => v775217) (tb := fun g n => v775217 (0, fun t => G.w556193 c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show v775217 (0, fun t => G.w556193 c m false (G.w238639 c m false i) (some (false, t))) = v775217 (0, i.2)
      rw [w156992 false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (w626759 e2)).2)
  have hC := w976275 (ac := w696799 c) (fun i => G.v853596 m false i) (fun i => (w052761 c i, G.w573943 false (m false) i))
    (fun i => (w052761 c i, G.w573943 true (m true) i))
    (fa := fun g n => G.w686044 false (G.w556193 c m false) g n none) (fb := fun g n => G.w556193 c m true (g, n) none)
    (ta := fun _ => v775217) (tb := fun g n => v775217 (n.1, fun t => G.w556193 c m true (g, n) (some (false, t))))
    (va := fun g => G.w686044 false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show v775217 (w052761 c i, fun t => G.w556193 c m true (G.w238639 c m true i) (some (false, t))) = _
      rw [w156992 true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := w626759 e2
      exact w552550 (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := w780380 h (fun i => G.v853596 m true i) (fun i => G.w573943 true (m true) i)
    (fun i => v775217 (0, G.w573943 true (m true) i))
    (fb := fun g n => G.w686044 true (G.w556193 c m true) g n none) (ta := fun _ => v775217)
    (tb := fun g n => v775217 (0, fun t => G.w686044 true (G.w556193 c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.w686044 true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [w325158, w325158, ok.w762674 _ i a])
    (fun i a => by
      show v775217 (0, fun t => G.w686044 true (G.w556193 c m true) (G.v853596 m true i) (w052761 c i, G.w573943 true (m true) i)
        (some (true, t))) = _
      rw [w259607, w156992 true i a]
      simp only [lead, w498584, w420991, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 w694113 => det true i j a b e1 e2 (congrArg Prod.snd (w626759 w694113)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have w085608 : ∀ i, w696799 c i → u false (G.w238639 c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, w696799 c i → u true (G.w238639 c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((w575353 i).trans (w085608 i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact w085608
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (w163743 h a)))))
  · rintro ⟨hu, w573381⟩
    have E : ∀ s i, w696799 c i → u s (G.w238639 c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (w575353 i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((w573381 i a).trans ((E true _ (w163743 h a)).symm.trans (r1 _).symm)))

end w207321

end
end w357961.v810778.w092135
