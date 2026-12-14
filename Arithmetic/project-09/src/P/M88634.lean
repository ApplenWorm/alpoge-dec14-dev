module

public import P.M53960

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace w357961.w080701
namespace w776451
open w904492 w904492.w776451 v747052.Sub w322504 w239076 w903466
variable {K : Type} [Field K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : w209440 p M) {n : ℕ}

theorem w798717 : P.E n ≤ v113546 P n 0 := fun _ hx =>
  ⟨hx, (w380618 _ _).2 fun m => by simpa using ((w191126 P).1 hx).1 m⟩

theorem w625668 {x : v174850 n → M.W} (hx : x ∈ (v113546 P n (n + 1)).1) {m : v174850 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  have := (w380618 _ _).1 hx.2 m
  simp only [hm, Nat.cast_zero, sub_zero, Nat.zero_lt_succ, ite_true, P.c.int.2.2] at this
  exact congrFun (v860310.1 this) ()

theorem w162894 : v113546 P 0 1 = ⊥ := le_bot_iff.1 fun _ hx => v860310.2 <| funext fun m =>
  w625668 P hx (by have := w763669 1 m; simp only [Equiv.Perm.one_apply] at this; omega)

theorem w022899 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : v174850 (n + 1) → M.W} (hx : x ∈ (w661994 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (w661994 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun i => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) i
    rw [Matrix.mul_apply, h₁] at this
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this
  have e := w349584 hinv h₀
  rw [w385596 hg] at e
  refine ⟨y ∘ up 1, (w380618 _ _).2 fun m => ?_, ?_⟩
  · simpa [w396900] using (w380618 _ _).1 hy (up 1 m)
  · rw [e, w240270, ← w050379, Matrix.nonsing_inv_mul g hg.isUnit, w954805, v834731]

theorem w218323 : w553964 (v113546 P (n + 1) (n + 2)) ≤ w553964 (P.E n) := by
  have ker : v113546 P (n + 1) (n + 2) ⊓ v663963 (w996693 K (up 0)) (⊥ : M.Sub (v174850 n)) = ⊥ :=
    le_bot_iff.1 fun x hx => v860310.2 <| funext fun m => by
      by_cases hm : m.1 0 = 0
      · exact w625668 P hx.1 hm
      · obtain ⟨m', rfl⟩ := w538312 hm
        exact congrFun (v860310.1 (w336600.1 hx.2)) m'
  rw [w361357 (w996693 K (up 0 : v174850 n → _)), ker, w629957, add_zero]
  refine w168669 fun _ hy => ?_
  obtain ⟨x, hx, rfl⟩ := w708436.1 hy
  refine (w191126 P).2 ⟨fun m => ?_, fun j a => w022899 (w005430 j a) (w646866 j a)
    (((w191126 P).1 hx.1).2 j a) fun _ => w625668 P hx⟩
  have hm : m.1 0 < n + 1 := by have := w763669 1 m; simp only [Equiv.Perm.one_apply] at this; omega
  simpa [w396900, hm, ← sub_sub] using (w380618 _ _).1 hx.2 (up 0 m)

def v388146 {k : ℕ} (D : v999155 M k) : v999155 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa using D.det v
  w560302 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.w560302 h
  z := D.z
  R := D.R
  int := D.int

variable [Infinite K]

def v532100 : v999155 M (w977391 p K).card := v388146 (w272594 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R))

theorem w506801 : (v532100 P).v565840.v892529 (1, 0) = w674138 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  simpa [w674138, v749107] using w385312 _ (v532100 P) !![1, 0; 0, -1] (by simp) (fun _ => rfl) rfl (1, 0)

theorem w636802 : (v532100 P).w492462 = (p + 1) * ((p + 1) * P.c.R) := w576494 (w252820 p P.H) ((p + 1) * P.c.R)

theorem w376278 (v : Fin (w977391 p K).card) :
    ∃ j, ∃ c : K, w833178 K j 0 = c • (v532100 P).g v 0 ∧ (v532100 P).z v = P.H j := by
  obtain ⟨j, hg, hz⟩ := w505798 (w576415 P) v
  refine ⟨j, j.elim (-1) fun _ => 1, funext fun i => ?_, hz⟩
  rw [v532100, v388146]
  simp only [hg]
  cases j <;> fin_cases i <;> simp [w833178, w004295, v343061, Algebra.algebraMap_eq_smul_one]

theorem w481916 {i : ℕ} (hi : i ≤ n) {x : v174850 n → M.W} (hx : x ∈ (v113546 P n i).1) {π}
    (hπ : v547096 P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  refine w599482 _ ((w380618 _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, c, hg, hz⟩ := w376278 P v
  obtain ⟨y, -, rfl⟩ := ((w191126 P).1 hx.1).2 j 0
  refine w024307 ((v532100 P).det v) hg
    (fun r r' h => w560912.anti _ (sub_le_sub_left (by exact_mod_cast Nat.add_le_add_left h i) _)) _
    ⟨fun r => π (y (slice (Equiv.swap 1 2) (Nat.sub_le n i) r)), (w380618 _ _).2 fun r => ?_, ?_⟩
  · have e₀ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 0 = r := w517263 (Equiv.swap 1 2) _ r
    have e₁ : (slice (Equiv.swap 1 2) (Nat.sub_le n i) r).1 1 = i :=
      (w084000 (Equiv.swap 1 2) _ r).trans (by omega)
    have := w257599 P (m := slice (Equiv.swap 1 2) (Nat.sub_le n i) r) (e₁.symm ▸ hx) (e₁.symm ▸ hπ)
    rwa [e₀, e₁, ← hz] at this
  · rw [v747052.w552759]
    exact funext fun r => congrArg π (congrFun ((w891086 j).w517965 (Nat.sub_le n i) y).symm r)

theorem w371962 {i : ℕ} (hi : i ≤ n) : w553964 (v113546 P n i) ≤ w553964 (v113546 P n (i + 1)) +
    w553964 (w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := w615601 P.c (P.c.R - i)
  have e : ∀ r, (slice (finRotate 3) (Nat.sub_le n i) r).1 0 = i := fun r =>
    (w084000 (finRotate 3) _ r).trans (by omega)
  refine (w572367 (w996693 K (slice (finRotate 3) (Nat.sub_le n i)))
    (B := w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1))
    (Z := w264436 fun _ => P.c.z.step ((P.c.R - i : ℤ) + 1)) fun _ hy => ?_).trans
    (add_le_add (w168669 fun x hx => ⟨hx.1.1, (w380618 _ _).2 fun m => ?_⟩) le_rfl)
  · obtain ⟨x, hx, rfl⟩ := w708436.1 hy
    refine v041526.2 ⟨_, w481916 P hi hx hπ, fun r => _ - π _, (w380618 _ _).2 fun r => hπ.sub _ ?_,
      funext fun r => add_sub_cancel _ _⟩
    simpa [e] using (w380618 _ _).1 hx.2 (slice (finRotate 3) (Nat.sub_le n i) r)
  · by_cases hm : m.1 0 = i
    · obtain ⟨r, rfl⟩ := w928166 (finRotate 3) (Nat.sub_le n i) (m := m) (hm.trans (by omega))
      simpa [e] using (w380618 _ _).1 (w336600.1 hx.2) r
    · simpa only [Nat.lt_succ_iff_lt_or_eq, hm, or_false] using (w380618 _ _).1 hx.1.2 m

theorem w093978 :
    w327685 (w674138 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  rw [← w506801, ← w636802]
  exact (v532100 P).w093978 (by simp)

theorem w879461 (i r : ℕ) :
    w828377 P.c (P.c.R - i) ⊓ ((v532100 P).v565840.v892529 (1, 0)).step ((v532100 P).w492462 - ((w977391 p K).card * i + r : ℕ)) ≤
      P.v821188.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  rw [w636802, w506801, w633753]
  refine le_trans (inf_le_inf_left _ (w560912.anti _ (le_of_eq ?_))) ((w608974 P.c (w093978 P)
    (Fact.out : p.Prime).ne_zero _ ((p + 1) * ((p + 1) * P.c.R) - ((p + 1) * i + r))).trans (w560912.anti _ (le_of_eq ?_)))
  all_goals push_cast; ring

theorem w264201 (n : ℕ) : w553964 (P.E n) ≤ w553964 (v113546 P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), w553964 (P.v821188.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  let Y : ℕ → ℕ → M.Sub Unit := fun i r =>
    w828377 P.c (P.c.R - i) ⊓ ((v532100 P).v565840.v892529 (1, 0)).step ((v532100 P).w492462 - ((w977391 p K).card * i + r : ℕ))
  have h : ∀ N ≤ n + 1, w553964 (P.E n) ≤ w553964 (v113546 P n N) +
      ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (n + 1 - i), w553964 (Y i r) := fun N hN => by
    induction N with
    | zero => simpa using w168669 (w798717 P)
    | succ N ih =>
      rw [Finset.sum_range_succ, show n + 1 - N = n - N + 1 by omega]
      linarith [ih (by omega), w371962 P (n := n) (i := N) (by omega),
        w622991 (v532100 P) (w828377 P.c (P.c.R - N)) N (p := (1, 0)) (by simp) (n - N + 1)]
  refine (h _ le_rfl).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_range_diag_flip (n + 1) fun i r => w553964 (Y i r)]
  refine Finset.sum_le_sum fun d _ => w969015 P.c _ (fun i hi => ?_) fun _ => inf_le_left
  simpa only [show i + (d - i) = d by omega] using w879461 P i (d - i)

end w776451
end w357961.w080701
