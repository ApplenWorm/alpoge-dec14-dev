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
  simp [w977391]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem w576494 (z : OnePoint K → M.F) (R : ℕ) : (w272594 (w977391 p K) z R).w492462 = (p + 1) * R := by
  simp [v999155.w492462, w272594, w633753]

theorem w505798 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) (v : Fin (w977391 p K).card) :
    ∃ t, (w272594 (w977391 p K) (w252820 p y) R).g v = w004295 (v343061 p t) ∧
      (w272594 (w977391 p K) (w252820 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((w977391 p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show w381057 R (y (Function.invFun (v343061 p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (v343061 p).injective t, (hy t).w381057]

variable (K) in
def w833178 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def w381272 (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem w888662 (j : OnePoint (ZMod p)) : (w833178 K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [w833178, Matrix.det_fin_two]
theorem w005430 (j : OnePoint (ZMod p)) (a : ZMod p) : (w582721 (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [w582721, Matrix.det_fin_three]
theorem w646866 (j : OnePoint (ZMod p)) (a : ZMod p) : w582721 (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [w582721]
theorem w584827 (j : OnePoint (ZMod p)) (a : ZMod p) :
    w582721 (K := K) p j a = w381272 (algebraMap _ K a) * w582721 p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [w582721, w381272, Matrix.mul_apply, Fin.sum_univ_three]
theorem w891086 (j : OnePoint (ZMod p)) :
    w014822 (w582721 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (w833178 K j) := by
  unfold w014822
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [w582721, w833178, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem w547374 (a : K) : w014822 (w381272 a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold w014822
  ext i k; fin_cases i <;> fin_cases k <;> simp [w381272, Equiv.swap_apply_of_ne_of_ne]
theorem w385596 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : v174850 n → M.W) :
    v089970 M.W (w491520 g⁻¹ n) (v089970 M.W (w491520 g n) y) = y := by
  rw [w240270, ← w050379, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), w954805,
      v834731]
private theorem w003254 {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem w620155 {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (w264436 X).1) :
    v089970 M.W (w741098 !![-1, 0; 0, (1 : K)] e) w ∈ (w264436 X).1 := by
  rw [w380618] at hw ⊢
  intro i
  rw [w830422, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : w881701 !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [w881701]
    have h1 : w881701 !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [w881701]
    rw [show w741098 !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [w741098, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : w209440 p M) {n : ℕ}
theorem w191126 {x : v174850 n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : v174850 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (w661994 (w582721 p j a) (P.z j a) P.c.R n).1 := by
  simp only [w209440.E, v747052.Sub.v105341, Submodule.mem_inf, w904492.w042289.v048871]
  rw [w661994, w954805, v747052.Sub.v117787, w380618]
def v113546 (n i : ℕ) : M.Sub (v174850 n) :=
  P.E n ⊓ w264436 fun m : v174850 n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem w842935 {i : ℕ} {j : OnePoint (ZMod p)} {y : v174850 n → M.W}
    (hy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (v113546 P n i).1) (m : v174850 n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using w122900 m
  obtain ⟨d, hd, w424745⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := w928166 (Equiv.swap 1 2) hd (m := m) (by simpa using w424745)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = v089970 M.W (w741098 (w833178 K j)⁻¹ (d + 1))
      (v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(w891086 j).w517965 hd y, w240270, ← w582074,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (w888662 j)), w593872,
      v834731]
  have hx := (w380618 _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, w830422, w424745]
  refine w003254 _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using w084000 (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : v999155 M (w977391 p K).card := w272594 (w977391 p K) (w786367 P.c.z P.z j) P.c.R
theorem w752334 {j : OnePoint (ZMod p)} {y : v174850 n → M.W}
    (hy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    v089970 M.W (w741098 (w004295 (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).w915440 (d + 1)).1 := by
  refine w904492.w042289.v048871.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = w004295 (v343061 p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    w505798 (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((w264436 fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (w741098 ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (w380618 _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using w517263 (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (v113546 P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (w380618 _ _).2 fun m => by simpa using ((w191126 P).1 hy).1 m⟩
    simpa [h1] using w842935 P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((w191126 P).1 hy).2 j s
    rw [w584827, w050379, w963817] at hwy
    have hy' : v089970 M.W (w491520 (w381272 (algebraMap _ K s)) n) w = y := by
      simpa [w385596 (w005430 j 0)] using congrArg (v089970 M.W (w491520 (w582721 (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * w004295 OnePoint.infty =
        !![-1, 0; 0, 1] * w004295 (v343061 p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [w004295, v343061, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (w547374 _).w517965 hd w, w240270, ← w582074, hB, w582074, ← w240270]
    refine ⟨_, w620155 ((w380618 _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using w517263 (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (w380618 _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem w659230 (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).w629235 ((star P j).v498322 a)).w467236 (w004295 OnePoint.infty) P.c :=
  w023178.w120855 (w569116.w560443 _ (by simp [w554659]) _) a
theorem w576415 (j : OnePoint (ZMod p)) : w327685 (P.H j) ((p + 1) * P.c.R) := by
  have hR := w576494 (K := K) (p := p) (w786367 P.c.z P.z j) P.c.R
  have hinf : (w004295 (K := K) OnePoint.infty).det ≠ 0 := by simp [w554659]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [w659230, v999155.v498322, Int.ceil_intCast], ?_, ?_⟩ <;> rw [w659230]
  · refine top_unique ?_
    calc ⊤ = (w657597.const ⊤).w467236 (w004295 OnePoint.infty) P.c := by rw [w657597.w450087 hinf,
        v174840.w601996]
      _ ≤ _ := w657597.w866856 (c := P.c) (w657597.v186788.2 fun e => le_top.trans_eq (v999155.w421981 _ ?_ e).symm)
    simp only [v999155.v498322, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (w657597.const ⊥).w467236 (w004295 OnePoint.infty) P.c := w657597.w866856 (c := P.c) (w657597.v186788.2 fun e => ?_)
      _ = ⊥ := by rw [w657597.w450087 hinf, v174840.w044499]
    have h0 : (star P j).v498322 (N + 1) = 0 := by
      simp [v999155.v498322, hR]
    rw [h0]
    exact (v999155.w561718 _ e).trans_le bot_le
theorem w257599 {j : OnePoint (ZMod p)} {y : v174850 n → M.W} {m : v174850 n}
    (hy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y ∈ (v113546 P n (m.1 1)).1) {π}
    (hπ : v547096 P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using w122900 m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := w928166 (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using w517263 (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := w576494 (K := K) (p := p) (w786367 P.c.z P.z j) P.c.R
  have hidx : (star P j).v498322 (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [v999155.v498322, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := v547096.w600011 P.c (𝔟 := (star P j).w629235 (m.1 0 + m.1 1 + 1))
    (by simp [w554659]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (v999155.w194391 _ le_rfl (w752334 P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using w842935 P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [w659230, hidx]
  simpa [hr] using key

end w776451
end w357961.w080701
