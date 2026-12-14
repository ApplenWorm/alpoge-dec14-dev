module
public import P.M34132
public import P.M68287
public import P.M85189
public import P.M79874

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w283786

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w080701.w063112 w357961.w560388 w903466 v767560 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w683685 (hW : w356041) (w512847 : w369767 Z) (L : w325693 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → v617641) (l : List ℕ) (hl : l.Nodup) :
    w521195 ((l.map fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine w146707 S hW w512847 (w418294 _ hB k)
      ⟨_, u k, w599229.w561073 L hB k, w278098 _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine w546263 S _ (fun e => w599229.w561073 L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact w646176 (w600146 _ B hjk).subset_compl_right (w278098 _ _ _ _ j)

theorem w025471 (hW : w356041) (w512847 : w369767 Z) (L : w325693 p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : v617641) (u : ℕ → v617641) : w521195 (w494603 S L B Z s u) ∧ v050344 Z (w494603 S L B Z s u) := by
  have w779088 : w521195 (w381257 (w884317 L.a L.lo) fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) :=
    w683685 S hW w512847 L hB u (w884317 (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have w601594 : ∀ J : Set ℝ, (∀ e ∈ w884317 (L.a : ℝ) L.lo, w861882 L.a B e ⊆ J) →
      (w381257 (w884317 L.a L.lo) fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) = 0 ∨
        w304091 (w943132 S n Z J) (w381257 (w884317 L.a L.lo) fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) :=
    fun J w513829 => w546263 S _ (fun e => w599229.w561073 L hB e) u J (w884317 (L.a : ℝ) L.lo).toList fun e he =>
      w646176 (w513829 e (Finset.mem_toList.1 he)) (w278098 _ _ _ _ e)
  have w797648 : ∀ e ∈ w884317 (L.a : ℝ) L.lo, w861882 L.a B e ⊆ (w058728 L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [w058728, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have w921091 : w118222 (L.a : ℝ) ⊆ (w058728 L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [w058728, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : w497057 S n (w186447 r L.a L.b L.c) Z s ∈ w943132 S n Z (w118222 L.a) :=
    ⟨_, s, w599229.w303855 L, w461790 _ _ _, rfl⟩
  have hcst : w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s ∈ w943132 S n Z (w058728 L.a L.lo B) :=
    ⟨_, s, w599229.w368586 L hB, w911970 _ _ _ _ _, rfl⟩
  have h1 := w146707 S hW w512847 (w008887 _) hhi
    (w601594 _ fun e _ μ hμ => hμ.1.2) w779088
  have hy : w304091 (w943132 S n Z (w058728 L.a L.lo B)ᶜ) (w497057 S n (w186447 r L.a L.b L.c) Z s ⊞₂
      w381257 (w884317 L.a L.lo) fun e => w497057 S n (w130026 r L.a L.c L.w675108 B e) Z (u e)) := by
    have w871371 := w387573 S w921091 hhi
    rcases w601594 _ w797648 with h | h
    · rw [h, w360789]
      exact w304091.pt w871371
    · exact w304091.box (w304091.pt w871371) h
  have h2 := w146707 S hW w512847 (w235003 _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold w494603
    rw [w661912 _ (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact w783751 (w012580 S w512847 hy) (w119199 S (w599229.w368586 L hB) w512847 s)

theorem w439264 {a : w228079 r} (ha : w192414 n a) (g : w328301) {E : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (hE : w369767 E) (v : v617641) : g • w497057 S n a E v = w497057 S n a (w205776 g E) v := by
  cases v with
  | none => exact (w883580.Cone.w339247 S (fun i => ha _)).eqv g E hE
  | some w => exact (w883580.Cone.w339247 S ha).eqv g _ (w137077.w954222 hE _)

theorem w766592 (L : w325693 p n) {B : Set ℝ} (hB : MeasurableSet B) (s : v617641) (u : ℕ → v617641) :
    Eqv fun Z : w131897 → Fin (r + 1) → ZMod (p ^ n) => w494603 S L B Z s u := by
  intro g E hE
  show g • w494603 S L B E s u = w494603 S L B (w205776 g E) s u
  have hk : ∀ e v, g • w497057 S n (w130026 r L.a L.c L.w675108 B e) E v = w497057 S n (w130026 r L.a L.c L.w675108 B e) (w205776 g E) v :=
    fun e v => w439264 S (w599229.w561073 L hB e) g hE v
  simp only [w494603, w497732, w093033, hk, w439264 S (w599229.w303855 L) g hE,
    w439264 S (w599229.w368586 L hB) g hE]

end w920300.w651662.w283786

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

theorem w889005 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {B : Set ℝ} (hB : w129042 L B) (s : v617641) (u : ℕ → v617641) :
    (∀ Z : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 Z → w521195 (w494603 S L B Z s u) ∧ v050344 Z (w494603 S L B Z s u)) ∧
      Eqv fun Z : w131897 → Fin (r + 1) → ZMod (p ^ n) => w494603 S L B Z s u :=
  ⟨fun _ w512847 => w283786.w025471 S hW w512847 L hB.1 s u, w283786.w766592 S L hB.1 s u⟩

end w920300.w651662
