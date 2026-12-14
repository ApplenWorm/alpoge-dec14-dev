import P.M55354
import P.M18829

set_option autoImplicit false
namespace w258468.w553083
open w419881.w688233
open w341306.w618655.w419764 (w597550 pm)
open w213030 (v754230 w070426 w268385)
def w379601 (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (v752736 (v754230 0 t (Fin s → Option (Fin (n + 1))))) → w452652 b (v752736 (v754230 0 t (Fin s → Option (Fin (n + 1)))))
def w007812 (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := w379601 c.unpair.1 c.unpair.2
theorem w203248 (n s : ℕ) : w007812 (n.pair s) = w379601 n s := by simp only [w007812, Nat.unpair_pair]
theorem w971534 (K : w032377) {Γ : w632472} {n : Γ.α → ℕ} (h : w417231 Γ n) : w568236 Γ fun a => Fin (n a) := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem w857779 (K : w032377) (w510753 : w828453) (Γ : w632472) {c b : Γ.α → ℕ} (hc : w417231 Γ c) (hb : w417231 Γ b) : w418122 Γ fun a => w007812 (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have w780697 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : w417231 Γ fun a => (c a).unpair.1 := w597550 u1 hc
  have s : w417231 Γ fun a => (c a).unpair.2 := w597550 w780697 hc
  have n1 : w417231 Γ fun a => (c a).unpair.1 + 1 := w597550 (g := fun e => e + 1) Primrec.succ n
  have p := ((K.w455305 Γ _ (w971534 K n1)).1 _ s).2.1 _ (w268385 K Γ 0 _)
  have a := w510753 Γ b _ _ hb n p
  exact a
theorem w888401 (log : w419881.w688233.w938007) (w537204 : w419881.w688233.w032377) (w201059 : w419881.w688233.w807413) : w258468.w843058 := by
  intro rc w510753
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : w417231 (((top L).w899098 fun _ => ℕ).w899098 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := w857779 w537204 w510753 _ k (w537204.mor ((top L).w899098 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (w537204.bdd ((top L).w899098 fun _ => ℕ) (fun _ => Unit) (w537204.w698839 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (w537204.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => w007812 z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, w379601 n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := w201059 L (fun a M => ∃ b ≤ M, w007812 a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, w417231 (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((w537204.w455305 (top L) _ (w971534 w537204 (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, w579066⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend w707904.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : w007812 (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [w203248, w379601, w070426 W 0 x w579066] at q'
  exact ⟨b, lb, q' i⟩
end w258468.w553083
