import P.M86607
import P.M61079

set_option autoImplicit false
namespace w399838.w814828
open w581521 w581521.w380013 w399838.Y
theorem w284825 [w028937] {S : w632472} {j k : ℕ} {X : Prop} {P : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} {e : X = w632955 P}
    (o : X) (h : w476069.w761373 (w476069.w353565 · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : w063846) (C : D.v410370) (g : w837581 D C), Top.w976102 D →
    w213904 ((w943200 D).v873474 ((w943200 C).v873474 ((w943200 g).v873474 S))) k w943200 fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D C p), e.tow837581 = g → c < p → P e c :=
  fun D C g s => v132842 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (w060607.w461592 b a), h.2⟩
end w399838.w814828
