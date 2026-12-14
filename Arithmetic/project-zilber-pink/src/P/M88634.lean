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
private theorem w648818 (m : v174850 n) (k : Fin 3) : m.1 k ≤ n := by
  have h := w122900 m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem w650472 {i : ℕ} {x : v174850 n → M.W} : x ∈ (v113546 P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : v174850 n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [v113546, v747052.Sub.v105341, Submodule.mem_inf, w380618]

theorem w798717 : P.E n ≤ v113546 P n 0 := fun x hx =>
  (w650472 P).2 ⟨hx, fun m => by simpa using ((w191126 P).1 hx).1 m⟩
theorem w625668 {x : v174850 n → M.W} (hx : x ∈ (v113546 P n (n + 1)).1) {m : v174850 n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((w650472 P).1 hx).2 m
theorem w162894 : v113546 P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    w625668 P hx (Nat.le_zero.1 (w648818 m 0))
theorem w022899 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : v174850 (n + 1) → M.W} (hx : x ∈ (w661994 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (w661994 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := v747052.Sub.v501117.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := w349584 hinv h₀
  rw [w385596 hg] at hq
  refine ⟨y ∘ up 1, (w380618 _ _).2 fun m => ?_, ?_⟩
  · simpa [w396900] using (w380618 _ _).1 hy (up 1 m)
  · rw [hq, w240270, ← w050379, Matrix.nonsing_inv_mul g hg.isUnit, w954805, v834731]
theorem w218323 : w553964 (v113546 P (n + 1) (n + 2)) ≤ w553964 (P.E n) := by
  have w441061 : v113546 P (n + 1) (n + 2) ⊓ v747052.Sub.v663963 (w996693 K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact w625668 P hA hm
    · obtain ⟨m', rfl⟩ := w538312 hm
      exact congrFun ((w491894 _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (v113546 P (n + 1) (n + 2)).map (w996693 K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [w491894]
    obtain ⟨hE, hc⟩ := (w650472 P).1 hx
    refine (w191126 P).2 ⟨fun m => ?_, fun j a => w022899 (w005430 j a) (w646866 j a)
      (((w191126 P).1 hE).2 j a) fun _ => w625668 P hx⟩
    have := w648818 m 0
    simpa [w396900, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [w361357 (w996693 K (up (n := n) 0)) _, w441061, w629957, add_zero]
  exact w367611.monotone hle

def v388146 {k : ℕ} (D : v999155 M k) : v999155 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  w560302 v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.w560302 h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def v532100 : v999155 M (w977391 p K).card := v388146 (w272594 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R))
theorem w506801 : (v532100 P).v565840.v892529 (1, 0) = w674138 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [v532100, w674138, w385312 _ (v388146 _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [v749107]
theorem w636802 : (v532100 P).w492462 = (p + 1) * ((p + 1) * P.c.R) := w576494 (M := M) (w252820 p P.H) _
theorem w376278 (v : Fin (w977391 p K).card) :
    ∃ j, ∃ c : K, w833178 K j 0 = c • (v532100 P).g v 0 ∧ (v532100 P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := w505798 (K := K) (w576415 P) v
  have hg' : (v532100 P).g v = w004295 (v343061 p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [w833178, w004295, v343061], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [w833178, w004295, v343061, Algebra.algebraMap_eq_smul_one], hz⟩
theorem w481916 {i : ℕ} (hi : i ≤ n) {x : v174850 n → M.W} (hx : x ∈ (v113546 P n i).1) {π}
    (hπ : v547096 P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine w599482 (v532100 P) ((w380618 _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := w376278 P v
  rw [hz, show (v532100 P).R v = (p + 1) * P.c.R from rfl]
  refine w024307 ((v532100 P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := v089970 M.W (w491520 (w582721 (K := K) p j 0)⁻¹ n) x
  have hxy : v089970 M.W (w491520 (w582721 (K := K) p j 0) n) y = x := by
    rw [w240270, ← w050379, Matrix.nonsing_inv_mul _ (w005430 j 0).isUnit, w954805, v834731]
  have hs := (w891086 (K := K) j).w517965 hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (w380618 _ _).2 fun r => ?_, ?_⟩
  · have h2 := w084000 (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := w517263 (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := w257599 P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [w830422, map_sum]
theorem w371962 {i : ℕ} (hi : i ≤ n) : w553964 (v113546 P n i) ≤ w553964 (v113546 P n (i + 1)) +
    w553964 (w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := w615601 P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have w512847 : v113546 P n i ⊓ (w264436 fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).v663963 (w996693 K (slice (finRotate 3) hd)) ≤ v113546 P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [v747052.Sub.v205885, w491894, w380618] at hz
    obtain ⟨hE, hm⟩ := (w650472 P).1 hc
    refine (w650472 P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := w648818 m 0
      obtain ⟨r, rfl⟩ := w928166 (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (v113546 P n i).map (w996693 K (slice (finRotate 3) hd)) ≤ w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1) ⊔
        w264436 fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [w491894]
    refine Submodule.mem_sup.2 ⟨_, w481916 P hi hx hπ, _, (w380618 _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using w084000 (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((w650472 P).1 hx).2 (slice (finRotate 3) hd r))
  exact (w572367 _ hle).trans (add_le_add_left (w367611.monotone w512847) _)
theorem w093978 :
    w327685 (w674138 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (w272594 (w977391 p K) (w252820 p P.H) ((p + 1) * P.c.R)).w093978 (p := v749107 OnePoint.infty) (by simp [v749107])
  rwa [w576494] at h
theorem w879461 (i r : ℕ) :
    w828377 P.c (P.c.R - i) ⊓ ((v532100 P).v565840.v892529 (1, 0)).step ((v532100 P).w492462 - ((w977391 p K).card * i + r : ℕ)) ≤
      P.v821188.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := w608974 P.c (w093978 P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [w506801, w636802, w633753, w209440.v821188]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem w723261 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem w264201 (n : ℕ) : w553964 (P.E n) ≤ w553964 (v113546 P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), w553964 (P.v821188.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have w427663 : ∀ k ≤ n + 1, w553964 (P.E n) ≤ w553964 (v113546 P n k) +
      ∑ i ∈ Finset.range k, w553964 (w731930 (v532100 P) (w828377 P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using w367611.monotone (w798717 P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), w371962 P (n := n) (i := k) (by omega)]
  refine (w427663 (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => w622991 (v532100 P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [w723261]
  refine Finset.sum_le_sum fun d _ => w969015 P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using w879461 P i (d - i)
end w776451
end w357961.w080701
