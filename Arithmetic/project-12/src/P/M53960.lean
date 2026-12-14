module

public import P.M63844
public import P.M22760

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w776451
open w904492 w904492.w776451 v747052.Sub w322504 w239076
variable {K : Type} [Field K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem w633753 : (w977391 p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [w977391, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem w576494 (z : OnePoint K → M.F) (R : ℕ) : (w272594 (w977391 p K) z R).w492462 = (p + 1) * R := by
  simp [v999155.w492462, w272594, w633753]

theorem w505798 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) (v : Fin (w977391 p K).card) :
    ∃ t, (w272594 (w977391 p K) (w252820 p y) R).g v = w004295 (v343061 p t) ∧
      (w272594 (w977391 p K) (w252820 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((w977391 p K).equivFin.symm v).2
  refine ⟨t, congrArg w004295 ht.symm, ?_⟩
  change w381057 R (y (Function.invFun (v343061 p) ((w977391 p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (v343061 p).injective, (hy t).w381057]

variable (K) in
def w833178 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def w381272 (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem w888662 (j : OnePoint (ZMod p)) : (w833178 K j).det ≠ 0 := by
  cases j <;> simp [w833178]

theorem w005430 (j : OnePoint (ZMod p)) (a : ZMod p) : (w582721 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [w582721, Matrix.det_fin_three]

theorem w646866 (j : OnePoint (ZMod p)) (a : ZMod p) : w582721 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [w582721]

theorem w584827 (j : OnePoint (ZMod p)) (a : ZMod p) :
    w582721 (K := K) p j a = w381272 (algebraMap _ K a) * w582721 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [w582721, w381272, Matrix.mul_apply, Fin.sum_univ_three]

theorem w891086 (j : OnePoint (ZMod p)) :
    w014822 (w582721 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (w833178 K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [w582721, w833178, Equiv.swap_apply_def]

theorem w547374 (a : K) : w014822 (w381272 a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [w381272, Equiv.swap_apply_def]

theorem w385596 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : v174850 n → M.W) :
    v089970 M.W (w491520 g⁻¹ n) (v089970 M.W (w491520 g n) y) = y := by
  rw [w240270, ← w050379, Matrix.mul_nonsing_inv g hg.isUnit, w954805, v834731]

variable (P : w209440 p M) {n : ℕ}

theorem w191126 {x : v174850 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : v174850 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (w661994 (w582721 p j a) (P.z j a) P.c.R n).1 := by
  rw [w209440.E, v695908, w661994, w954805, v747052.Sub.v117787, w380618]
  simp only [w042289.v048871]

def v113546 (n i : ℕ) : M.Sub (v174850 n) :=
  P.E n ⊓ w264436 fun m : v174850 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem w842935 {i : ℕ} {j : OnePoint (ZMod p)} {y : v174850 n → M.W}
    (hy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (v113546 P n i).1) (m : v174850 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := w763669 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := w928166 (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (w264436 fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine w356671 (w879700 (w888662 j) _) ?_
    rw [← (w891086 j).w517965 hd]
    refine (w380618 _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (w084000 (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (w380618 _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (w380618 _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : v999155 M (w977391 p K).card := w272594 (w977391 p K) (w786367 P.c.z P.z j) P.c.R

theorem w752334 {j : OnePoint (ZMod p)} {y : v174850 n → M.W}
    (hy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    v089970 M.W (w741098 (w004295 (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).w915440 (d + 1)).1 := by
  refine w042289.v048871.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := w505798 (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (v522024.v347674 ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (w380618 _ _).2 fun r => ?_, rfl⟩
    have hy' : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (v113546 P n 0).1 :=
      ⟨hy, (w380618 _ _).2 fun m => by simpa using ((w191126 P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := w517263 (Equiv.swap 0 1) hd r
    simpa [e] using w842935 P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((w191126 P).1 hy).2 j a
    rw [w584827, w050379, w963817] at e
    obtain rfl : v089970 M.W (w491520 (w381272 (algebraMap _ K a)) n) y' = y := by
      rw [← w385596 (w005430 j 0) y, ← e, w385596 (w005430 j 0)]
    rw [(w547374 _).w517965 hd, w240270, ← w582074]
    refine w024307 (c := -1) (by rw [w554659]; exact one_ne_zero) ?_
      (fun r r' h => w560912.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (w380618 _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [w004295, v343061, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := w517263 1 hd r
      simpa [e] using (w380618 _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem w659230 (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).w629235 ((star P j).v498322 a)).w467236 (w004295 OnePoint.infty) P.c := rfl

theorem w576415 (j : OnePoint (ZMod p)) : w327685 (P.H j) ((p + 1) * P.c.R) := by
  have hg : (w004295 (K := K) OnePoint.infty).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  rw [← w576494 (K := K) (w786367 P.c.z P.z j)]
  refine ⟨fun a => by simp only [w659230, v999155.v498322, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).w629235 ((star P j).v498322 (-(star P j).w492462)) = w657597.const ⊤ := w657597.ext (funext fun e =>
      (v999155.w421981 _ (by rw [v999155.v498322, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (w657597.w951173 e).symm)
    rw [w659230, this, w657597.w450087 hg, v174840.w601996]
  · have h₀ : (star P j).v498322 ((star P j).w492462 + 1) = 0 := by
      rw [v999155.v498322, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).w629235 0 = w657597.const ⊥ :=
      w657597.ext (funext fun e => (v999155.w561718 _ e).trans (w657597.w068711 e).symm)
    rw [w659230, h₀, this, w657597.w450087 hg, v174840.w044499]

theorem w257599 {j : OnePoint (ZMod p)} {y : v174850 n → M.W} {m : v174850 n}
    (hy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (v113546 P n (m.1 1)).1) {π}
    (hπ : v547096 P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := w763669 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := w928166 (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := w517263 (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).v498322 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [v999155.v498322, Int.ceil_sub_natCast, Int.ceil_natCast, w576494]
    omega
  rw [w659230, idx]
  have := v547096.w600011 P.c (𝔟 := (star P j).w629235 _) (by rw [w554659]; exact one_ne_zero)
    ((star P j).w194391 le_rfl (w752334 P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using w842935 P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end w776451
end w357961.w080701
