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

lemma w608066 {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (w207321 T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev w506622 (T η : ℕ) := v188849 T × v188849 η
abbrev w581521 (T η : ℕ) := v188849 T × F × v188849 η
def v775217 {η : ℕ} (n : F × v188849 η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma w626759 {η : ℕ} : Function.Injective (v775217 (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma w049747 {T : ℕ} (a b : v188849 T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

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
  w178086 (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma w257741 {s : Bool} {g g' : v188849 T} (h : ∀ t, G.H t = s → g t = g' t) : G.v804236 s g = G.v804236 s g' := by
  funext r
  unfold v804236 v481252
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma w261560 (m : w506622 T η → v188849 η) (i : w506622 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, v156606, w573943, Pi.add_apply]
  split_ifs with h
  · rw [w585962 h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma w325158 (i : w506622 T η) (t : Fin T) : G.v853596 m true i t = m (G.H t) i (G.φ t) := by
  simp only [v853596, v073241, Bool.cond_true, Pi.add_apply, w261560, v156606, w573943]
  cases h : G.H t
  · simp
  · simp [w585962 h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma w259607 {V : Type} (s : Bool) (u : w581521 T η → V) (i : w506622 T η) :
    G.w686044 s u (G.v853596 m s i) (w052761 c i, G.w573943 s (m s) i) = u (G.w238639 c m s i) := by
  rw [w686044, v853596, w049747, w238639]
lemma w383437 (s : Bool) (i : w506622 T η) (g : v188849 T) (n : F × v188849 η) : G.w238639 c m s i = (g + G.v156606 s n.2, n) ↔
    G.v853596 m s i = g ∧ (w052761 c i, G.w573943 s (m s) i) = n := by
  rw [w238639, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [v853596, e, w049747], by rintro rfl; rw [v853596, w049747]⟩

lemma w552550 {m : w506622 T η → v188849 η} (h : w851305 c Prod.fst m) : w851305 c (G.mid m) (G.w573943 false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [w573943, w573943, e, add_left_inj] at d
  exact h i j a b e r d

structure v364617 (G : w207321 T η) (c : w506622 T η → Bool ⊕ w613442 → F) (m : Bool → w506622 T η → v188849 η) : Prop where
  w762674 : ∀ s i, w696799 c i → m s (v804134 c i) = m s i
  names : ∀ s, w851305 c (G.v073241 m s) (m s)

lemma v364617.w704707 (h : G.v364617 c m) (s : Bool) (i j : w506622 T η) (a : w696799 c i) (b : w696799 c j)
    (e : G.w238639 c m s i = G.w238639 c m s j) : i = j := by
  simp only [w238639, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.v804236 s i.1 = G.v804236 s j.1 := w257741 fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [v073241, w261560, ht] using this
  simpa only [w573943, this, add_left_inj] using e.2.2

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
  have fl : ∀ s p, G.w556193 c m s p none = 1 ↔ ∃ i, w696799 c i ∧ G.w238639 c m s i = p :=
    fun s => w030610 (r := none) fun _ => rfl
  have fr : ∀ s g n, G.w686044 s (G.w556193 c m s) g n none = 1 ↔
      ∃ i, w696799 c i ∧ G.v853596 m s i = g ∧ (w052761 c i, G.w573943 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [w383437])
  have fs : ∀ s g n, G.w556193 c m s (g, n) none = 1 ↔ ∃ i, w696799 c i ∧ G.v073241 m s i = g ∧ (w052761 c i, G.w573943 s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [w238639, Prod.mk.injEq])
  have w156992 : ∀ s i, w696799 c i → G.w556193 c m s (G.w238639 c m s i) = _ := fun s i a => w178086 (ok.w704707 s) a
  have nm : ∀ s i j, w696799 c i → w696799 c j → G.v853596 m s i = G.v853596 m s j →
      (w052761 c i, G.w573943 s (m s) i) = (w052761 c j, G.w573943 s (m s) j) → i = j := fun s i j a b e e' =>
    ok.w704707 s i j a b (((w383437 s i _ _).2 ⟨e, e'⟩).trans ((w383437 s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [w780380 h (G.v853596 m true) (G.w573943 true (m true)) (fun i => v775217 (0, G.w573943 true (m true) i)) (fr true),
    w976275 (ac := w696799 c) (G.v853596 m false) (fun i => (w052761 c i, G.w573943 false (m false) i))
      (fun i => (w052761 c i, G.w573943 true (m true) i)) (fr false) (fs true),
    w976275 (ac := w696799 c) Prod.fst (fun i => (0, i.2)) (fun i => (w052761 c i, G.w573943 false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, w259607, w747903 (ok.w704707 _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, w694113⟩
      have k : ∀ i, w696799 c i → u true (G.w238639 c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((w694113 i a).trans (k _ (w163743 h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (w163743 h a)).symm)⟩
  · exact fun i a => congrArg (fun w => v775217 (0, w)) (funext fun t => congrFun (w156992 false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (w626759 e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => v775217 (w052761 c i, w)) (funext fun t => congrFun (w156992 true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (w626759 e')
  · exact fun i a => funext fun t => by rw [w325158, w325158, ok.w762674 _ i a]
  · intro i a
    rw [w259607, w156992 true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (w626759 d)).2)

end w207321

end
end w357961.v810778.w092135
