import P.M86899
import P.M88165
set_option autoImplicit false

noncomputable section
namespace w258468.w213030
open w419881.w688233
open w341306.w618655.w419764 (w597550 pm)

def v754230 (k : ℕ) (t : ℕ → ℂ) (T : Type) [w707904 T] (i : T) : ℂ := t (k.pair (w707904.cd i))
def w217011 (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  w947202 m (v754230 0 t (Fin C)) (v754230 2 t (Fin N)) (v754230 3 t (Fin s ⊕ Fin r)) (v754230 4 t (Option (Fin r))) →
    v426013 R n m (v754230 0 t (Fin C)) (v754230 1 t ℕ) (v754230 2 t (Fin N)) (v754230 3 t (Fin s ⊕ Fin r)) (v754230 4 t (Option (Fin r)))
def w993658 (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  w217011 R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem w936306 (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : w993658 R (m.pair (C.pair (N.pair (s.pair r)))) = w217011 R m C N s r := by
  simp only [w993658, Nat.unpair_pair]
theorem w070426 (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [w707904 T] (x : T → ℂ) (h : W k = Function.extend w707904.cd x 0) : v754230 k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [v754230, Nat.unpair_pair]
    rw [h]
    exact w707904.inj.extend_apply x 0 i
theorem w268385 (K : w032377) (Γ : w632472) (k : ℕ) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : w295602 Γ fun a => v754230 k (Γ.arr a) (ι a) := by
  have i : w417231 (Γ.w899098 ι) fun z => w707904.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := w597550 (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.w780666.2.2.1 (Γ.w899098 ι) _ j
  exact a
theorem w193735 (K : w032377) (w660164 : w482937) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : w632472) {c n : Γ.α → ℕ} (hc : w417231 Γ c) (hn : w417231 Γ n) : w418122 Γ fun a => w993658 R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have w780697 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := w597550 w780697 hc
  have c2 := w597550 w780697 c1
  have w915672 := w597550 w780697 c2
  have a := w660164 Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (w597550 u1 hc) (w597550 u1 c1) (w597550 u1 c2) (w597550 u1 w915672) (w597550 w780697 w915672) (w268385 K Γ 0 _) (w268385 K Γ 1 fun _ => ℕ) (w268385 K Γ 2 _) (w268385 K Γ 3 _) (w268385 K Γ 4 _)
  exact a

theorem w350245 (log : w419881.w688233.w938007) (w537204 : w419881.w688233.w032377) (w201059 : w419881.w688233.w807413) (w660164 : w258468.w482937) : w258468.w915406 := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : w417231 (((top L).w899098 fun _ => ℕ).w899098 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := w193735 w537204 w660164 kl.1 _ k (w537204.mor ((top L).w899098 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (w537204.bdd ((top L).w899098 fun _ => ℕ) (fun _ => Unit) (w537204.w698839 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (w537204.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => w993658 R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, w217011 R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (v754230 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := w201059 L (fun a M => ∃ b ≤ M, w993658 R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, w579066, w247127, w187560, w850106, w392929⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend w707904.cd κ 0 ∧ W 1 = Function.extend w707904.cd e 0 ∧ W 2 = Function.extend w707904.cd ξ 0 ∧
      W 3 = Function.extend w707904.cd η 0 ∧ W 4 = Function.extend w707904.cd v 0 :=
    ⟨fun j => [Function.extend w707904.cd κ 0, Function.extend w707904.cd e 0, Function.extend w707904.cd ξ 0, Function.extend w707904.cd η 0, Function.extend w707904.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : w993658 R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [w936306, w217011, w070426 W 0 κ w579066, w070426 W 1 e w247127, w070426 W 2 ξ w187560, w070426 W 3 η w850106, w070426 W 4 v w392929] at q'
  exact ⟨b, lb, q' hy⟩

end w258468.w213030
