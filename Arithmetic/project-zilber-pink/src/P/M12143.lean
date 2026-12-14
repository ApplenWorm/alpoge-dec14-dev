import P.M06210
import P.M26497

set_option autoImplicit false
namespace w399838.J
open w581521
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : w911996}
theorem v933449 (G : Sc) : w733626^[0] G = G := rfl
theorem w674330 (G : Sc) : w733626^[1] G = w733626 G := by rw [Function.iterate_one]
theorem w399631 (G : Sc) : w733626^[2] G = w733626 (w733626 G) := by rw [Function.iterate_succ_apply', w674330]
theorem w514551 (G : Sc) : w733626^[3] G = w733626 (w733626 (w733626 G)) := by rw [Function.iterate_succ_apply', w399631]
theorem w532452 (G : Sc) : w733626^[4] G = w733626 (w733626 (w733626 (w733626 G))) := by rw [Function.iterate_succ_apply', w514551]
theorem w196953.v512875 (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = w733626^[k] G) (h : ∀ F, w265480 F → B m ≤ F → X (T (w733626^[i] F))) : w196953 m (k + i) X :=
  .v940888 k fun F g l => e _ ▸ h F g l
theorem w196953.v156606 (h : w196953 m i X) (g : w265480 F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = w733626^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (w733626^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem w196953.v228444 (M : v858877 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = w733626^[k] (w399838.v023688 (w733626^[j] G)))
    (h : ∀ F, w265480 F → B m ≤ F → X (T (w733626^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : w196953 (m + 1) k X :=
  .v023688 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem w196953.w733344 (h : ∀ F G, w265480 F → B m ≤ F → (∀ R, w399838.v023688 (w733626 (w733626^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : w196953 (m + 1) 0 X := fun G _ l =>
  h _ G (w834767 a) le_rfl (by have := (w904261 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → w265480 F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (w834767 a) le_rfl

theorem w658188 {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : w123946 a z) (l : a ≤ b) : w123946 b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem w599072 {K α : Type} [Field K] {T : w385834 K} [v405338 K α] {a b : ℕ} {P : T.W → α → Prop} (h : w108942 T a P) (l : a ≤ b) : w108942 T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => w658188 (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => w658188 (q.2 μ) l⟩
theorem w788870 {D : w063846} {a b : ℕ} (h : w224615 D a) (l : a ≤ b) : w224615 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => w658188 (h.2.2 j) l⟩
theorem w594520 (h : w451509 F S) (l : ∀ R, w524132 R → F R ≤ G R) : w451509 G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, w658188 n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => w599072 (h.w779923 D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def w645653 (S : w911996) : Prop := w451509 w042989 S ∧ ∀ D, w102596 (S.C D)
theorem v452872 (h : w196953 m i w811516) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : w811516 w042989 :=
  (h _ (w834767 a.1) le_rfl).imp fun _ n => w594520 n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem v940478 (n : w645653 S) : w196953 13 0 fun F => w451509 F S := fun _ _ l => w594520 n.1 fun R _ => (w925203 13 R).trans (l R)
theorem w115076 : w196953 13 0 w886645 := fun _ g l => ⟨g, fun R => (w925203 13 R).trans (l R)⟩
theorem w730013 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : w524132 R) :
    w733626^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end w399838.J
