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

private theorem w937071 : 2 * D.w492462 = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem w086221 (e : ℕ) : D.w915440 e = ⨅ v, (w022620 (D.z v) (D.R v)).v663963 (w194193 (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => w327440.w664210 (D.det v) (D.v210382 v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem w224072 : w889322.v813164 D.w915440 := fun α β e => le_iInf fun v =>
  (v747052.Sub.v146988 _ (iInf_le _ v)).trans (w327440.w862293 (D.det v) (D.v210382 v) α β e)

theorem w933833 {α β : K} (h : D.w932892 (β, -α)) (e : ℕ) : (D.w915440 (e + 1)).v663963 (w271316 α β e) = D.w915440 e := by
  rw [w387068, w387068, w322504.v693648]
  exact iInf_congr fun v => w327440.w074371 (D.det v) (D.v210382 v)
    (by simpa [v957874, sub_eq_add_neg] using h.2 v) e

private theorem w593642 {p : K × K} (hp : D.w932892 p) (e : ℕ) :
    (D.w915440 (e + 1)).v663963 (w271316 p.2 (-p.1) e) = D.w915440 e := by
  have h := D.w933833 (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : w271316 p.2 (-p.1) e = (-1 : K) • w271316 (-p.2) p.1 e := by
    ext i j
    simp only [w271316, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, v747052.Sub.w956577 isUnit_one.neg, h]

private theorem w875163 : D.w524508.natDegree ≤ 2 * D.w492462 := by
  rw [w937071]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => w175413.w628479 _ _ _)

private theorem w177838 (e : ℕ) : v747052.Sub.v663963 (M := M.tov747052) (w165934 D.w524508 e (e + 2 * D.w492462)) ⊥ = ⊥ :=
  w011500 (w042289.v364800 _ D.det) e _ D.w875163

private theorem w225287 (e : ℕ) :
    v747052.Sub.map (M := M.tov747052) (w042289.w615550 D.g (fun v => 2 * D.R v) (e + 2 * D.w492462)) ⊤ = ⊤ ∧
      v747052.Sub.v663963 (M := M.tov747052) (w042289.w615550 D.g (fun v => 2 * D.R v) (e + 2 * D.w492462)) ⊥ =
        v747052.Sub.map (w165934 D.w524508 e (e + 2 * D.w492462)) ⊤ := by
  rw [w937071]
  exact v175771 D.g D.det D.w560302 (fun v => 2 * D.R v) e

private theorem w782483 (e : ℕ) : D.w915440 e = (w042289.w947419 (fun v => 2 * D.R v) fun v =>
    w022620 (D.z v) (D.R v)).v663963 (w042289.w615550 D.g (fun v => 2 * D.R v) e) := by
  rw [w042289.w234715, w086221]

theorem w486383 (e : ℕ) :
    v747052.Sub.map (M := M.tov747052) (w165934 D.w524508 e (e + 2 * D.w492462)) ⊤ ≤ D.w915440 (e + 2 * D.w492462) := by
  rw [← (D.w225287 e).2, w782483]
  exact v747052.Sub.v698166 _ bot_le

private theorem w084935 (e : ℕ) : (D.w915440 (e + 2 * D.w492462)).v663963 (w165934 D.w524508 e (e + 2 * D.w492462)) = ⊤ :=
  top_unique (v747052.Sub.w122697.1 (D.w486383 e))

private theorem w558381 (p : K × K) (A : M.Sub (Fin 0)) : A.map (w781849 p 0) = ⊥ := by
  rw [v747052.Sub.w791961 A ⊥, v747052.Sub.v985778]

theorem w371211 {p : K × K} (hp : D.w932892 p) (e : ℕ) :
    w322504.w553964 (M := M) ((D.w915440 e).map (w781849 p e)) = D.w687699 e := by
  rcases e with _ | e
  · rw [w558381, w322504.w629957, w687699, sub_self]
  · rw [w687699, w151658.w607057 hp.1 (D.w915440 (e + 1)), D.w593642 hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem w474817 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.w915440 e).map (w781849 p e) :=
  w151658.w259485 D.w224072 hp

private theorem w943353 (e : ℕ) :
    w322504.w553964 (D.w915440 (e + 2 * D.w492462)) = e * M.v296260 + ∑ v, ((D.z v).v463997 + D.R v * M.v296260) := by
  obtain ⟨w069986, ker⟩ := D.w225287 e
  rw [w042289.w125694 (D.w177838 e) ker, w084935, w782483, v747052.Sub.v116500, w069986,
    top_inf_eq, w042289.w513946, w322504.w038050, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).w499633, w022620, w918782, Finset.sum_range]

private theorem w996084 {e : ℕ} (he : 2 * D.w492462 < e) : D.w687699 e = M.v296260 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.w492462 := ⟨e - 1 - 2 * D.w492462, by omega⟩
  rw [w687699, show d + 1 + 2 * D.w492462 - 1 = d + 2 * D.w492462 by omega, w943353, w943353]
  push_cast
  ring

theorem w254140 {p : K × K} (hp : D.w932892 p) {e : ℕ} (he : 2 * D.w492462 < e) : (D.w915440 e).map (w781849 p e) = ⊤ :=
  w042289.w260732 le_top ((D.w371211 hp e).trans (D.w996084 he)).ge

theorem w872725 (e : ℕ) :
    w322504.w553964 (D.w915440 (e + 2 * D.w492462)) = e * M.v296260 + ∑ v, ((D.z v).v463997 + D.R v * M.v296260) := D.w943353 e

private theorem w758142 : Antitone D.v498322 := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem w615572 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.v498322 s = D.v498322 a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [v498322, v498322, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem w875601 : 2 * D.w492462 < D.v498322 (-D.w492462) := by
  rw [v498322, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem w787226 : D.v498322 (D.w492462 + 1) = 0 := by
  rw [v498322, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem w663251 (p : K × K) (hp : D.w932892 p) : w023178 fun a => (D.w915440 (D.v498322 a)).map (w781849 p _) := by
  refine w023178.v415705 (fun a b h => D.w474817 hp.1 (D.w758142 h)) (fun a => ?_)
    ⟨_, D.w254140 hp D.w875601⟩ ⟨D.w492462 + 1, by rw [w787226, w558381]⟩
  obtain ⟨ε, hε, h⟩ := D.w615572 a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def v892529 (p : K × K) : M.F := if hp : D.w932892 p then (D.w663251 p hp).w392085 else 0
theorem w542641 {p : K × K} (hp : D.w932892 p) (a : ℝ) : (D.v892529 p).step a = (D.w915440 (D.v498322 a)).map (w781849 p _) := by
  simp [v892529, hp]

theorem w679123 (e : ℕ) : D.w643321 e e = D.w915440 e := w327440.w517660 _
theorem w600021 {e e' : ℕ} (h : e ≤ e') : D.w643321 e e' ≤ D.w915440 e' := w327440.w945189 D.w224072 h

private theorem w936905 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.w643321 e e').map (w781849 p e') = (D.w915440 e).map (w781849 p e) := w327440.w402342 hp h

private theorem w366050 {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.w643321 e E ≤ D.w643321 e' E :=
  (w327440.w859094 h h').trans (w327440.v199028 (D.w600021 h) E)

variable [Infinite K]

private theorem w687354 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.w932892 p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.v957874 v (v749107 s) ≠ 0 :=
    eventually_all.2 fun v => w151658.w207981 fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (w151658.w207981 h)).exists
  exact ⟨v749107 s, ⟨w420380 s, hs⟩, hl⟩

private theorem w154810 : ∃ p, D.w932892 p := (D.w687354 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem w007549 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.w643321 e (e' + 1) ⊓ (D.w915440 e').map (w271316 α β e') = (D.w643321 e e').map (w271316 α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (v747052.Sub.v146988 _ (D.w600021 he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.w687354 h
    refine w327440.w522458 (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.w224072
      ⟨w175413.w429412 _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (v747052.Sub.v663963 · _) (w132857 p.2 (-p.1) d).symm).trans (D.w593642 hp d)
  · rw [w132857]
    exact w327440.v991562 he (by have := w042289.w949625 α β; omega)

private theorem w249443 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.w643321 e (e' + 1)).v663963 (w271316 α β e') ⊓ D.w915440 e' = D.w643321 e e' := by
  have := congrArg (v747052.Sub.v663963 (w271316 α β e')) (D.w007549 h he)
  rwa [v747052.Sub.v584414, v747052.Sub.v466605, v747052.Sub.v466605, w151658.w974448 h, sup_bot_eq, sup_bot_eq] at this

private theorem w094244 {p : K × K} (hp : D.w932892 p) {e e' : ℕ} (he : e ≤ e') :
    (D.w643321 e (e' + 1)).v663963 (w271316 p.2 (-p.1) e') = D.w643321 e e' := by
  rw [← D.w249443 (w151658.w197641 hp.1) he, left_eq_inf, ← D.w593642 hp]
  exact v747052.Sub.v698166 _ (D.w600021 (he.trans e'.le_succ))

theorem w519317 (e j : ℕ) : w322504.w553964 (D.w643321 e (e + j)) = w322504.w553964 (D.w915440 e) + j * D.w687699 e := by
  obtain ⟨p, hp⟩ := D.w154810
  induction j with
  | zero => simpa using congrArg w322504.w553964 (D.w679123 e)
  | succ j ih =>
    rw [← add_assoc, w151658.w607057 hp.1 (D.w643321 e (e + j + 1)), D.w094244 hp (Nat.le_add_right e j), ih,
      D.w936905 hp.1 (by omega), D.w371211 hp]
    push_cast
    ring

private theorem w316865 {e e' : ℕ} (he : 2 * D.w492462 < e) (h : e ≤ e') : D.w643321 e e' = D.w915440 e' := by
  refine w042289.w260732 (D.w600021 h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [w519317, D.w996084 he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.w492462 := ⟨e - 2 * D.w492462, by omega⟩
  rw [add_right_comm, w872725, w872725]
  push_cast
  ring

omit [Infinite K] in
private theorem w634987 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.w492462 + 1) ≤ e' + 2 * D.w492462 := by omega

theorem w242365 (e : ℕ) : (D.w977455 e).v795985 := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | w681963
  · exact v747052.Sub.w791961 _ _
  have deg := D.w875163
  have lin := w042289.w949625 α β
  have comm : w165934 D.w524508 (e' + 1) (e' + 2 * D.w492462 + 1) * w271316 α β e' =
      w271316 α β (e' + 2 * D.w492462) * w165934 D.w524508 e' (e' + 2 * D.w492462) := by
    rw [w132857, w132857, w042289.w250377 _ (by omega), w042289.w250377 _ (by omega),
      mul_comm D.w524508]
  rw [w977455, w977455, add_right_comm e' 1, v747052.Sub.v915491, comm, ← v747052.Sub.v915491,
    ← D.w249443 h (D.w634987 e w681963), v747052.Sub.v584414, w084935, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem w869793 : Monotone D.w977455 := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | w681963
  · exact (v747052.Sub.w791961 _ _).le
  · exact v747052.Sub.v698166 _ (D.w366050 (min_le_min_right _ h) (D.w634987 e₂ w681963))

set_option linter.unusedSectionVars false in
theorem w561718 (e' : ℕ) : D.w977455 0 e' = ⊥ := by
  have bot : D.w643321 0 (e' + 2 * D.w492462) = ⊥ :=
    (congrArg (w327440.v814383 · _) (v747052.Sub.w791961 (D.w915440 0) ⊥)).trans (w327440.w902203 _ _)
  rw [w977455, Nat.zero_min, bot, w177838]

theorem w421981 {e : ℕ} (he : 2 * D.w492462 < e) (e' : ℕ) : D.w977455 e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | w681963
  · exact v747052.Sub.w791961 _ _
  · rw [w977455, D.w316865 (by omega) (D.w634987 e w681963), w084935]

theorem w718667 {e e' : ℕ} (h : e ≤ e') : D.w643321 e e' ≤ D.w977455 e e' := by
  rcases lt_or_ge (2 * D.w492462) e with he | he
  · exact le_top.trans_eq (D.w421981 he e').symm
  · rw [w977455, min_eq_left (he.trans (Nat.le_succ _))]
    exact v747052.Sub.w122697.1 (w327440.v991562 h (by have := D.w875163; omega))

theorem w194391 {e e' : ℕ} (h : e' ≤ e) : D.w915440 e' ≤ D.w977455 e e' :=
  (D.w679123 e').ge.trans ((D.w718667 le_rfl).trans (D.w869793 h e'))

omit [Infinite K] in
private theorem w979481 {p : K × K} (hp : D.w932892 p) : w175413.val p (2 * D.w492462) D.w524508 ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), w175413.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, w881701 (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w175413.w772498]
    | insert v s w573381 ih =>
      rw [Finset.sum_insert w573381, Finset.prod_insert w573381, w175413.v939105 p (w175413.w628479 _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => w175413.w628479 _ _ _)),
        w175413.w994723]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [w937071]
  exact prod _

omit [Infinite K] in
private theorem w735780 {p : K × K} (hp : D.w932892 p) (e e' : ℕ) :
    (D.w977455 e e').map (w781849 p e') ≤ (D.w915440 e).map (w781849 p e) := by
  rcases eq_or_ne e' 0 with rfl | w681963
  · exact (w558381 p _).trans_le bot_le
  rw [← v747052.Sub.w583701 (D.w979481 hp).isUnit, ← w327440.w591810 p D.w875163 rfl,
    ← v747052.Sub.v708928]
  refine (v747052.Sub.v146988 _ (v747052.Sub.v142627 _ _)).trans ?_
  rw [D.w936905 hp.1 (D.w634987 e w681963)]
  exact D.w474817 hp.1 (min_le_left _ _)

private theorem w123015 {p : K × K} (hp : D.w932892 p) (e : ℕ) :
    (D.w977455 e e).map (w781849 p e) = (D.w915440 e).map (w781849 p e) :=
  (D.w735780 hp e e).antisymm (v747052.Sub.v146988 _ (D.w194391 le_rfl))

def w629235 (e : ℕ) : w657597 M := ⟨D.w977455 e, D.w242365 e⟩

private theorem w988491 (e : ℕ) {p : K × K} (hp : D.w932892 p) : (D.w629235 e).v892529 p = (D.w915440 e).map (w781849 p e) :=
  le_antisymm (iSup_le (D.w735780 hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.w123015 hp e).ge)

theorem w541162 (e : ℕ) : (D.w629235 e).v857391 = D.w687699 e := by
  obtain ⟨p, hp⟩ := D.w154810
  rw [← w657597.w453610 _ hp.1, D.w988491 e hp, D.w371211 hp]

theorem w722305 (e : ℕ) : (D.w629235 e).w015542 := by
  refine ⟨e * D.w687699 e - w322504.w553964 (D.w915440 e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.w629235 e).w934474 (Nat.le_add_left j e)).trans ?_
  have low : w322504.w553964 (D.w643321 e (e + j)) ≤ w322504.w553964 ((D.w629235 e).b (e + j)) :=
    w322504.w168669 (D.w718667 (Nat.le_add_right e j))
  rw [w519317] at low
  simp only [w541162, Nat.cast_add]
  linarith

theorem w515711 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.w629235 e).v892529 p = (D.w977455 e e).map (w781849 p e) := by
  refine (w042289.w260732 (le_iSup (α := M.Sub Unit) (fun e' => ((D.w629235 e).b e').map (w781849 p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.w154810
  rw [show (⨆ e', _) = (D.w629235 e).v892529 p from rfl, w657597.w453610 _ hp, w541162, ← D.w371211 hp', ← D.w123015 hp']
  rcases e with _ | e
  · rw [w558381, w558381]
  · exact ((D.w629235 _).w863589 hp'.1 e).trans ((D.w629235 _).w863589 hp e).symm

theorem w203641 (e : ℕ) {p : K × K} (hp : D.w932892 p) : (D.w629235 e).v892529 p = (D.w915440 e).map (w781849 p e) :=
  D.w988491 e hp

private theorem w657098 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.w932892 (w110438 g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.w643321 e (e' + q)).v663963 (w165934 (w881701 g 0 ^ q) e' (e' + q)) = D.w643321 e e' := by
  induction q with
  | zero => exact (congrArg (v747052.Sub.v663963 · _) (w042289.w672041 e')).trans (v747052.Sub.w814341 _)
  | succ q ih =>
    have step := D.w094244 hoff (he.trans (Nat.le_add_right e' q))
    rw [w110438, neg_neg, w132857] at step
    rw [pow_succ', ← w042289.w250377 _ (e' := e' + q) (by have := w175413.w628479 g 0 q; omega),
      ← v747052.Sub.v915491, ← ih]
    exact congrArg _ step

theorem w470286 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.w932892 (w110438 g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.w643321 e (e + j)).map (w194193 g q _) = (D.w629235 e).w324956 g q := by
  refine w042289.w260732 ?_ (le_of_eq ?_)
  · refine (v747052.Sub.v146988 _ (D.w718667 (Nat.le_add_right e j))).trans ?_
    rw [w042289.w210696 hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.w629235 e).b n).v663963 (w741098 g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := w042289.w125694 (w011500 (pow_ne_zero q (w175413.w168982 hg)) (e + i) q
      (w175413.w628479 g 0 q)) (w327440.w680078 hg q (e + i)) (D.w643321 e (e + i + q))
    rw [D.w657098 hoff (Nat.le_add_right e i), add_assoc, w519317, w519317, Nat.cast_add] at count
    rw [w657597.w476950 _ hg, w541162]
    linarith

theorem w134299 {e : ℕ} {𝔟 : w657597 M} (h : D.w915440 e ≤ 𝔟.b e) : D.w629235 e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.w154810
  have below : ∀ d ≤ e, D.w915440 d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.w593642 hp, ← 𝔟.sat _ _ d (w151658.w197641 hp.1)]
    exact v747052.Sub.v698166 _ ih) h hd
  refine w657597.v186788.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | w681963
  · exact (v747052.Sub.w791961 _ _).le
  rw [← (w042289.w563697 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.w492462) (by rw [w937071])]
  exact v747052.Sub.v698166 _ ((w327440.v199028 (below _ (min_le_left _ _)) _).trans
    (w327440.w945189 𝔟.sat.mul (D.w634987 e w681963)))

set_option linter.unusedSectionVars false in
theorem w686196 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, v747052.v968609 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    v747052.v968609 𝒰 (Fin e') (D.w977455 e e') ∧ v747052.v968609 𝒰 (Fin e') (D.w915440 e') := by
  have word : ∀ n, v747052.v968609 𝒰 (Fin n) (D.w915440 n) := fun n =>
    w327440.w259242 fun v => (w327440.w259242 fun j => (h v _).comap _).map _
  exact ⟨(w327440.w359045 fun i => (word _).map _).comap _, word e'⟩

theorem w677824 : (Set.range fun a => D.w629235 (D.v498322 a)).Finite := by
  refine ((Set.finite_Iic (2 * D.w492462 + 1)).image D.w629235).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.v498322 a) (2 * D.w492462 + 1), Set.mem_Iic.2 (min_le_right _ _), w657597.ext (funext fun e' => ?_)⟩
  simp only [w629235, w977455]
  rw [min_assoc, min_self]
theorem w209387 : Antitone fun a => D.w629235 (D.v498322 a) := fun _ _ h => D.w869793 (D.w758142 h)
theorem w936921 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.w629235 (D.v498322 s) = D.w629235 (D.v498322 a) :=
  (D.w615572 a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem w424821 : ∃ a, D.w629235 (D.v498322 a) = w657597.const ⊤ :=
  ⟨-D.w492462, w657597.ext (funext fun e => (D.w421981 D.w875601 e).trans (w657597.w951173 e).symm)⟩
theorem w378779 : ∃ a, D.w629235 (D.v498322 a) = w657597.const ⊥ :=
  ⟨D.w492462 + 1, w657597.ext (funext fun e => (D.w787226 ▸ D.w561718 e).trans (w657597.w068711 e).symm)⟩
def v565840 : w569116 M :=
  ⟨fun a => D.w629235 (D.v498322 a), D.w677824, fun _ => D.w722305 _, D.w209387, D.w936921, D.w424821, D.w378779⟩
abbrev h (D : v999155 M k) (w484989 : M.v296260 = 1) : w569116 M := D.v565840
end v999155
end w904492
end w357961
