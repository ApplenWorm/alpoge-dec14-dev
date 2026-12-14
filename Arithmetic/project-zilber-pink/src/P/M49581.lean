module
public import P.M91655
import P.M93096
import P.M20613

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

namespace v999155
variable {k : ℕ} (D : v999155 M k)

private theorem v210382 (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem w387068 (e : ℕ) :
    D.w915440 e = ⨅ v, w327440.v272779 (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

theorem w086221 (e : ℕ) : D.w915440 e = ⨅ v, (w022620 (D.z v) (D.R v)).v663963 (w194193 (D.g v) (2 * D.R v) e) := by
  rw [w387068]
  refine iInf_congr fun v => w327440.w664210 (D.det v) (D.v210382 v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem w224072 : w889322.v813164 D.w915440 := fun α β e =>
  le_iInf fun v => (v747052.Sub.v146988 _ (iInf_le _ v)).trans (w327440.w862293 (D.det v) (D.v210382 v) α β e)

private theorem w347510 {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.w915440 (e + 1)).v663963 (w271316 α β e) = D.w915440 e := by
  rw [w387068, w387068, w322504.v693648]
  exact iInf_congr fun v => w327440.w074371 (D.det v) (D.v210382 v) (h v) e

theorem w933833 {α β : K} (h : D.w932892 (β, -α)) (e : ℕ) : (D.w915440 (e + 1)).v663963 (w271316 α β e) = D.w915440 e :=
  D.w347510 (fun v h0 => h.2 v (by simp only [v957874]; linear_combination h0)) e

private theorem w593642 {p : K × K} (hp : D.w932892 p) (e : ℕ) :
    (D.w915440 (e + 1)).v663963 (w271316 p.2 (-p.1) e) = D.w915440 e :=
  D.w347510 (fun v h0 => hp.2 v (by simp only [v957874]; linear_combination -h0)) e

private theorem w937071 : 2 * D.w492462 = ∑ v, 2 * D.R v := by rw [w492462, Finset.mul_sum]

private theorem w875163 : D.w524508.natDegree ≤ 2 * D.w492462 := by
  rw [w937071]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => w175413.w628479 _ _ _)

private theorem w177838 (e : ℕ) : v747052.Sub.v663963 (M := M.tov747052) (w165934 D.w524508 e (e + 2 * D.w492462)) ⊥ = ⊥ :=
  w011500 (w042289.v364800 (fun v => 2 * D.R v) D.det) e _ D.w875163

private theorem w225287 (e : ℕ) :
    v747052.Sub.map (M := M.tov747052) (w042289.w615550 D.g (fun v => 2 * D.R v) (e + 2 * D.w492462)) ⊤ = ⊤ ∧
      v747052.Sub.v663963 (M := M.tov747052) (w042289.w615550 D.g (fun v => 2 * D.R v) (e + 2 * D.w492462)) ⊥ =
        v747052.Sub.map (w165934 D.w524508 e (e + 2 * D.w492462)) ⊤ := by
  rw [w937071]
  exact v175771 D.g D.det D.w560302 _ e

private theorem w782483 (e : ℕ) : D.w915440 e = (w042289.w947419 (fun v => 2 * D.R v) fun v =>
    w022620 (D.z v) (D.R v)).v663963 (w042289.w615550 D.g (fun v => 2 * D.R v) e) := by
  rw [w042289.w234715, w086221]

theorem w486383 (e : ℕ) :
    v747052.Sub.map (M := M.tov747052) (w165934 D.w524508 e (e + 2 * D.w492462)) ⊤ ≤ D.w915440 (e + 2 * D.w492462) := by
  rw [← (D.w225287 e).2, w782483]
  exact v747052.Sub.v698166 _ bot_le

private theorem w084935 (e : ℕ) : (D.w915440 (e + 2 * D.w492462)).v663963 (w165934 D.w524508 e (e + 2 * D.w492462)) = ⊤ :=
  eq_top_iff.2 (v747052.Sub.w122697.1 (D.w486383 e))

private theorem w558381 (p : K × K) (A : M.Sub (Fin 0)) : A.map (w781849 p 0) = ⊥ := by
  rw [v747052.Sub.w791961 A ⊥, v747052.Sub.v985778]

theorem w872725 (e : ℕ) :
    w322504.w553964 (D.w915440 (e + 2 * D.w492462)) = e * M.v296260 + ∑ v, ((D.z v).v463997 + D.R v * M.v296260) := by
  rw [w042289.w125694 (D.w177838 e) (D.w225287 e).2, w084935, w322504.w038050,
    w782483, v747052.Sub.v116500, (D.w225287 e).1, top_inf_eq, w042289.w513946, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w022620, w918782, (D.int v).w499633]
  exact Fin.sum_univ_eq_sum_range (fun i => w322504.w553964 ((D.z v).step (D.R v - i))) _

private theorem w996084 {e : ℕ} (he : 2 * D.w492462 < e) : D.w687699 e = M.v296260 := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.w492462 := ⟨e - 1 - 2 * D.w492462, by omega⟩
  rw [w687699, show n + 1 + 2 * D.w492462 - 1 = n + 2 * D.w492462 by omega, w872725, w872725]
  push_cast
  ring

theorem w371211 {p : K × K} (hp : D.w932892 p) (e : ℕ) :
    w322504.w553964 (M := M) ((D.w915440 e).map (w781849 p e)) = D.w687699 e := by
  cases e with
  | zero => simp [w558381, w687699, w322504.w629957]
  | succ e =>
    rw [w687699, w151658.w607057 hp.1 (D.w915440 (e + 1)), D.w593642 hp e, Nat.add_sub_cancel]
    ring

theorem w474817 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.w915440 e).map (w781849 p e) :=
  w151658.w259485 D.w224072 hp

theorem w254140 {p : K × K} (hp : D.w932892 p) {e : ℕ} (he : 2 * D.w492462 < e) : (D.w915440 e).map (w781849 p e) = ⊤ :=
  w322504.w481802 le_top (by simp [D.w371211 hp, D.w996084 he, w322504.w038050])

private theorem w758142 : Antitone D.v498322 := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem w615572 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.v498322 s = D.v498322 a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [v498322, h]⟩

private theorem w875601 : 2 * D.w492462 < D.v498322 (-D.w492462) := by
  simp only [v498322, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem w787226 : D.v498322 (D.w492462 + 1) = 0 := by
  simp [v498322]

theorem w663251 (p : K × K) (hp : D.w932892 p) : w023178 fun a => (D.w915440 (D.v498322 a)).map (w781849 p _) :=
  w023178.v415705 (fun _ _ h => D.w474817 hp.1 (D.w758142 h))
    (fun a => (D.w615572 a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.w492462, D.w254140 hp D.w875601⟩ ⟨D.w492462 + 1, D.w787226 ▸ w558381 p _⟩
open Classical in
def v892529 (p : K × K) : M.F := if hp : D.w932892 p then (D.w663251 p hp).w392085 else 0
theorem w542641 {p : K × K} (hp : D.w932892 p) (a : ℝ) : (D.v892529 p).step a = (D.w915440 (D.v498322 a)).map (w781849 p _) := by
  simp [v892529, hp]

theorem w679123 (e : ℕ) : D.w643321 e e = D.w915440 e := w327440.w517660 _
theorem w600021 {e e' : ℕ} (h : e ≤ e') : D.w643321 e e' ≤ D.w915440 e' :=
  w327440.w945189 D.w224072 h

private theorem w936905 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.w643321 e e').map (w781849 p e') = (D.w915440 e).map (w781849 p e) := w327440.w402342 hp h

private theorem w979481 {p : K × K} (hp : D.w932892 p) : w175413.val p (2 * D.w492462) D.w524508 ≠ 0 := by
  have key : ∀ s : Finset (Fin k), w175413.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, w881701 (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.v957874 v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w175413.w772498]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, w175413.v939105 p
        (w175413.w628479 _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => w175413.w628479 _ _ _)), ih,
        w175413.w994723]; rfl
  rw [w937071, w524508, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem w634987 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.w492462 + 1) ≤ e' + 2 * D.w492462 := by
  omega

private theorem w735780 {p : K × K} (hp : D.w932892 p) (e e' : ℕ) :
    (D.w977455 e e').map (w781849 p e') ≤ (D.w915440 e).map (w781849 p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (w558381 p _).trans_le bot_le
  dsimp only [w977455]
  rw [← v747052.Sub.w583701 (D.w979481 hp).isUnit (w781849 p e'),
    ← w327440.w591810 p D.w875163 (e := e') (e' := e' + 2 * D.w492462) rfl, ← v747052.Sub.v708928]
  refine (v747052.Sub.v146988 _ (v747052.Sub.v142627 _ _)).trans ?_
  rw [D.w936905 hp.1 (D.w634987 e h.ne')]
  exact D.w474817 hp.1 (min_le_left _ _)

private theorem w094450 (α β : K) (e : ℕ) : w165934 D.w524508 (e + 1) (e + 2 * D.w492462 + 1) * w271316 α β e =
    w271316 α β (e + 2 * D.w492462) * w165934 D.w524508 e (e + 2 * D.w492462) := by
  have := D.w875163
  have := w042289.w949625 α β
  rw [w132857, w132857, w042289.w250377, w042289.w250377, mul_comm D.w524508] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem w869793 : Monotone D.w977455 := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | w681963
  · exact (v747052.Sub.w791961 _ _).le
  have h₁ := min_le_min_right (2 * D.w492462 + 1) h
  exact v747052.Sub.v698166 _ ((w327440.w859094 h₁ (D.w634987 e₂ w681963.ne')).trans
    (w327440.v199028 (D.w600021 h₁) _))

set_option linter.unusedSectionVars false in
theorem w561718 (e' : ℕ) : D.w977455 0 e' = ⊥ := by
  dsimp only [w977455]
  rw [Nat.zero_min]
  simp only [w643321, v747052.Sub.w791961 (D.w915440 0) ⊥, v747052.Sub.v985778, iSup_bot, D.w177838]

set_option linter.unusedSectionVars false in
theorem w686196 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, v747052.v968609 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    v747052.v968609 𝒰 (Fin e') (D.w977455 e e') ∧ v747052.v968609 𝒰 (Fin e') (D.w915440 e') := by
  have hG : ∀ n, v747052.v968609 𝒰 (Fin n) (D.w915440 n) := fun n =>
    w327440.w259242 fun v => .map _ (w327440.w259242 fun j => .comap _ (h v _))
  exact ⟨.comap _ (w327440.w359045 fun i => .map _ (hG _)), hG e'⟩


private theorem w687354 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.w932892 p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have w573381 : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((w151658.w207981 h).and
    (Filter.eventually_all.2 fun v => w151658.w207981 (w573381 v))).exists
  exact ⟨v749107 s, ⟨w420380 s, hs'⟩, hs⟩

private theorem w154810 : ∃ p, D.w932892 p :=
  (D.w687354 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem w007549 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.w643321 e (e' + 1) ⊓ (D.w915440 e').map (w271316 α β e') = (D.w643321 e e').map (w271316 α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.w687354 h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : w042289.w046221 D.w915440 (w881701 !![α, β; -q.2, q.1] 1) 1 := ⟨w175413.w429412 _ _, by
    rintro n _ rfl
    rw [show w881701 !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← w132857]
    exact D.w933833 (by simpa using hq) n⟩
  refine le_antisymm (w327440.w522458 hg D.w224072 hs e j)
    (le_inf ?_ (v747052.Sub.v146988 _ (D.w600021 he)))
  rw [w132857]
  exact w327440.v991562 he (by have := w042289.w949625 α β; omega)

private theorem w249443 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.w643321 e (e' + 1)).v663963 (w271316 α β e') ⊓ D.w915440 e' = D.w643321 e e' := by
  refine le_antisymm ?_ (le_inf (v747052.Sub.w122697.1 (le_inf_iff.1 (D.w007549 h he).ge).1) (D.w600021 he))
  have h1 := v747052.Sub.v698166 (w271316 α β e') (D.w007549 h he).le
  rw [v747052.Sub.v584414, v747052.Sub.v466605, v747052.Sub.v466605, w151658.w974448 h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem w094244 {p : K × K} (hp : D.w932892 p) {e e' : ℕ} (he : e ≤ e') :
    (D.w643321 e (e' + 1)).v663963 (w271316 p.2 (-p.1) e') = D.w643321 e e' := by
  rw [← D.w249443 (w151658.w197641 hp.1) he, left_eq_inf, ← D.w593642 hp e']
  exact v747052.Sub.v698166 _ (D.w600021 (Nat.le_succ_of_le he))

theorem w519317 (e j : ℕ) : w322504.w553964 (D.w643321 e (e + j)) = w322504.w553964 (D.w915440 e) + j * D.w687699 e := by
  obtain ⟨p, hp⟩ := D.w154810
  induction j with
  | zero => simp [w679123]
  | succ j ih =>
    rw [← add_assoc, w151658.w607057 hp.1, D.w094244 hp (Nat.le_add_right e j), ih,
      D.w936905 hp.1 (by omega), D.w371211 hp]
    push_cast
    ring

private theorem w417132 {e e' : ℕ} (h : e ≤ e') :
    w322504.w553964 (D.w643321 e e') = w322504.w553964 (D.w915440 e) + (e' - e : ℕ) * D.w687699 e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [w519317, Nat.add_sub_cancel_left]

private theorem w316865 {e e' : ℕ} (he : 2 * D.w492462 < e) (h : e ≤ e') : D.w643321 e e' = D.w915440 e' := by
  refine w322504.w481802 (D.w600021 h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [w519317, D.w996084 he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.w492462 := ⟨e - 2 * D.w492462, by omega⟩
  rw [show n + 2 * D.w492462 + j = n + j + 2 * D.w492462 by omega, w872725, w872725]
  push_cast
  linarith

theorem w242365 (e : ℕ) : (D.w977455 e).v795985 := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | w681963
  · exact v747052.Sub.w791961 _ _
  dsimp only [w977455]
  rw [show e' + 1 + 2 * D.w492462 = e' + 2 * D.w492462 + 1 by omega, v747052.Sub.v915491, w094450, ← v747052.Sub.v915491,
    ← D.w249443 h (D.w634987 e w681963.ne'), v747052.Sub.v584414, w084935, inf_top_eq]

theorem w421981 {e : ℕ} (he : 2 * D.w492462 < e) (e' : ℕ) : D.w977455 e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | w681963
  · exact v747052.Sub.w791961 _ _
  dsimp only [w977455]
  rw [min_eq_right he, D.w316865 (by omega) (by omega), w084935]

theorem w718667 {e e' : ℕ} (h : e ≤ e') : D.w643321 e e' ≤ D.w977455 e e' := by
  refine v747052.Sub.w122697.1 ?_
  rcases le_or_gt e (2 * D.w492462 + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact w327440.v991562 h (by have := D.w875163; omega)
  · rw [min_eq_right h2.le, D.w316865 (e := 2 * D.w492462 + 1) (e' := e' + 2 * D.w492462) (by omega) (by omega)]
    exact (v747052.Sub.v146988 _ le_top).trans (D.w486383 e')

theorem w194391 {e e' : ℕ} (h : e' ≤ e) : D.w915440 e' ≤ D.w977455 e e' :=
  (D.w679123 e').ge.trans ((D.w718667 le_rfl).trans (D.w869793 h e'))

def w629235 (e : ℕ) : w657597 M := ⟨D.w977455 e, D.w242365 e⟩

theorem w203641 (e : ℕ) {p : K × K} (hp : D.w932892 p) : (D.w629235 e).v892529 p = (D.w915440 e).map (w781849 p e) :=
  le_antisymm (iSup_le fun e' => D.w735780 hp e e')
    (le_iSup_of_le e (v747052.Sub.v146988 _ (D.w194391 le_rfl)))

theorem w541162 (e : ℕ) : (D.w629235 e).v857391 = D.w687699 e := by
  obtain ⟨p, hp⟩ := D.w154810
  rw [← w657597.w453610 _ hp.1, D.w203641 e hp, D.w371211 hp]

theorem w722305 (e : ℕ) : (D.w629235 e).w015542 := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.w629235 e).v857391 - w322504.w553964 ((D.w629235 e).b (e + j)) ≤
      e * D.w687699 e - w322504.w553964 (D.w915440 e) := fun j => by
    have := w322504.w168669 (D.w718667 (Nat.le_add_right e j))
    rw [w519317] at this
    rw [w541162]
    show _ - w322504.w553964 (D.w977455 e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.w687699 e - w322504.w553964 (D.w915440 e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (w657597.w934474 _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem w515711 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.w629235 e).v892529 p = (D.w977455 e e).map (w781849 p e) := by
  obtain ⟨q, hq⟩ := D.w154810
  have hlg : ∀ p : K × K, p ≠ 0 → w322504.w553964 (M := M) ((D.w977455 e e).map (w781849 p e)) =
      w322504.w553964 (D.w977455 e e) - w322504.w553964 (D.w977455 e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [w558381, w322504.w629957]
    | succ e => exact w657597.w863589 (D.w629235 (e + 1)) hp e
  have hq' : (D.w977455 e e).map (w781849 q e) = (D.w915440 e).map (w781849 q e) :=
    le_antisymm (D.w735780 hq e e) (v747052.Sub.v146988 _ (D.w194391 le_rfl))
  refine (w322504.w481802 (le_iSup_of_le e le_rfl) ?_).symm
  show w322504.w553964 ((D.w629235 e).v892529 p) ≤ w322504.w553964 ((D.w977455 e e).map (w781849 p e))
  rw [w657597.w453610 _ hp, w541162, hlg p hp, ← hlg q hq.1, hq', D.w371211 hq]

private theorem w657098 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.w932892 (w110438 g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.w643321 e (e' + q)).v663963 (w165934 (w881701 g 0 ^ q) e' (e' + q)) = D.w643321 e e' := by
  induction q with
  | zero => simp [w042289.w672041, v747052.Sub.w814341]
  | succ q ih =>
    have h := D.w094244 hoff (he.trans (Nat.le_add_right e' q))
    simp only [w110438, neg_neg] at h
    rw [← add_assoc, pow_succ', ← w042289.w250377 (w881701 g 0) (e := e') (e' := e' + q)
      (by have := w175413.w628479 g 0 q; omega), ← v747052.Sub.v915491,
      show w165934 (w881701 g 0) (e' + q) (e' + q + 1) = w271316 (g 0 0) (g 0 1) (e' + q) by rw [w132857]; rfl, h, ih]

theorem w470286 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.w932892 (w110438 g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.w643321 e (e + j)).map (w194193 g q _) = (D.w629235 e).w324956 g q := by
  refine w322504.w481802 ?_ ?_
  · rw [w042289.w210696 hg]
    exact le_iSup_of_le (e + j) (v747052.Sub.v146988 _ (v747052.Sub.v698166 _ (D.w718667 (Nat.le_add_right e j))))
  obtain ⟨n, hn, w841737⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [w657597.w476950 _ hg, w541162, hn]
  have h1 := w322504.w361357 (w194193 g q (n + q)) (D.w643321 e (n + q))
  rw [w327440.w680078 hg, inf_comm, ← v747052.Sub.v116500, w042289.w669972 (w011500
    (pow_ne_zero _ (w175413.w168982 hg)) n q (w175413.w628479 g 0 q)),
    D.w657098 hoff w841737, D.w417132 (by omega : e ≤ n + q), D.w417132 w841737,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem w134299 {e : ℕ} {𝔟 : w657597 M} (h : D.w915440 e ≤ 𝔟.b e) : D.w629235 e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.w915440 E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (w042289.w046221.v235622 𝔟.sat i).comap_eq E (E + i) rfl]
    exact v747052.Sub.w122697.1 ((w042289.w337181 D.w224072 E i i le_rfl).trans h)
  refine w657597.v186788.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | w681963
  · exact (v747052.Sub.w791961 _ _).le
  rw [← (w042289.w563697 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.w492462) (by rw [w937071])]
  exact v747052.Sub.v698166 _ ((w327440.v199028 (key _ (e - min e (2 * D.w492462 + 1)) (by omega)) _).trans
    (w327440.w945189 𝔟.sat.mul (D.w634987 e w681963.ne')))

theorem w677824 : (Set.range fun a => D.w629235 (D.v498322 a)).Finite :=
  ((Set.finite_Iic (2 * D.w492462 + 1)).image D.w629235).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.v498322 a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [w629235, w977455, min_assoc, min_self])
theorem w209387 : Antitone fun a => D.w629235 (D.v498322 a) :=
  fun _ _ h => w657597.v186788.2 (D.w869793 (D.w758142 h))
theorem w936921 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.w629235 (D.v498322 s) = D.w629235 (D.v498322 a) :=
  (D.w615572 a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem w424821 : ∃ a, D.w629235 (D.v498322 a) = w657597.const ⊤ :=
  ⟨-D.w492462, w657597.ext (funext fun e' => (D.w421981 D.w875601 e').trans (w657597.w951173 e').symm)⟩
theorem w378779 : ∃ a, D.w629235 (D.v498322 a) = w657597.const ⊥ :=
  ⟨D.w492462 + 1, w657597.ext (funext fun e' => by rw [D.w787226]; exact (D.w561718 e').trans (w657597.w068711 e').symm)⟩
def v565840 : w569116 M :=
  ⟨fun a => D.w629235 (D.v498322 a), D.w677824, fun _ => D.w722305 _, D.w209387, D.w936921, D.w424821, D.w378779⟩
abbrev h (D : v999155 M k) (w484989 : M.v296260 = 1) : w569116 M := D.v565840
end v999155
end w904492
end w357961
