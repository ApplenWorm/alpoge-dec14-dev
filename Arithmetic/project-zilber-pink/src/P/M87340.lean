import P.M62117
import P.M67266
import P.M33808

set_option autoImplicit false
namespace w399838.w561525
open w581521 w581521.w063846
open w926680 (w816164)
variable {F G : ℕ → ℕ} {D : w063846} {R R' B B' j k r M : ℕ} {κ : Type}
theorem w541192 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem w676590 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem w599283 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem w214441 (j R : ℕ) : R ≤ A j R := w599283 j.zero_le R
theorem w411932 (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.v791119 b).trans (N.w641148 b)
theorem w399056 (h : 9 ≤ j) : w265480 (A j) := ⟨w676590 j, w599283 h⟩
theorem w963061 (g : w265480 F) (R : ℕ) : R ≤ F R := (w214441 9 R).trans (g.le R)
theorem w429721 (g : w265480 F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (w963061 g) h R
theorem w045524 (g : w265480 F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem w806650 (g : w265480 F) (h : 0 < j) : w265480 F^[j] := ⟨w045524 g j, fun R => (g.le R).trans (w429721 g (j := 1) h R)⟩
theorem w014652 (g : w265480 F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← w541192, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem w433148 (F : ℕ → ℕ) (j : ℕ) : w733626^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem w203318 {K : Type} [CommRing K] {z : K} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem w914524 {K α : Type} [Field K] [v405338 K α] {z : α} (h : w436018 K R z) (l : R ≤ R') : w436018 K R' z := fun i => w203318 (h i) l
theorem w933837 {α : Type} [v405338 ℂ α] {S : α → Prop} (h : w671894 R S) (l : R ≤ R') : w671894 R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => w203318 (p.2 m) l⟩ ⟨q.1.trans l, fun m => w203318 (q.2 m) l⟩
theorem w892406 (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, w914524 h.2.2 l⟩
theorem w412931 {σ τ : Type} {α : Matrix σ τ ℚ} (h : w599178 R α) (l : R ≤ R') : w599178 R' α := fun i j => w203318 (h i j) l
theorem w962210 (h : v080436 M R) (l : R ≤ R') : v080436 M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem w157467 {Γ} (h : w816164 D Γ R) (l : R ≤ R') : w816164 D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem w023416 {n} {γ : w473129 n} (h : w421579 R γ) (l : R ≤ R') : w421579 R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem w893988 (h : w317122 D M R) (l : R ≤ R') : w317122 D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, w023416 u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨w023416 u.1 l, u.2⟩⟩
theorem w119390.mono {x : κ → ℂ} (h : w119390 R x) (l : R ≤ R') : w119390 R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => w203318 (u.2 i) l⟩⟩
theorem w145145.mono {y} (h : w145145 D R y) (l : R ≤ R') : w145145 D R' y := ⟨h.1, w914524 h.2 l⟩
theorem w309431.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : w309431 D K j η f) (l : ∀ z, K z → K' z) : w309431 D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem w992810 {η : _ → Fin r → ℂ} (h : w240050.w053045 M k η) : w890150 D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  w632733.K.w212795 (w632733.K.w001615 (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem w619618.mono {Γ} {u : _ → Fin r → ℂ} (h : w619618 F D B Γ k u) : w619618 G D B Γ k u :=
  ⟨⟨w157467 h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.w357546, h.sep⟩
theorem w221024.mono (h : w221024 F) : w221024 G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem w924324.mono (h : w924324 F) : w924324 G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨w892406 (a j).1 (f _), (a j).2.1, w412931 (a j).2.2.1 (f _), w412931 (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem w050361.mono (h : w050361 F) : w050361 G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨w157467 u.1 (f _), u.2⟩
theorem w412022.mono (h : w412022 F) : w412022 G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨w412931 u.1 (f _), w412931 u.2.1 (f _), u.2.2⟩
omit f in
theorem w483391 (g : w265480 F) (h : w883958 F) (j : ℕ) : w883958 F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := w429721 g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (w892406 s (w429721 g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => w893988 ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem w161096.mono (h : w161096 F D R) : w161096 G D R' := ⟨w892406 h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.w345994 B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => w893988 (h.gen B (l.trans b) M m) (f _)⟩
theorem w170516.mono (h : w170516 F D R) : w170516 G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem v753664.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (w295602 D.n ℝ → Fin r → ℂ) → Prop} (h : v753664 F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    v753664 G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end w399838.w561525
