import Mathlib
import P.M63070
import P.M00141

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open Finset w920401 w920401.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (w523590 ι)} {α D : ℕ}

theorem w721853 {κ : Type} (hL : v887503 α L) {F : κ → w523590 ι} (hF : ∀ a, w943200 (F a) ∧ ∀ j, v592540 j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : v887503 α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => v121055 (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem w519081 {u : w523590 ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem w701703 (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : w523590 ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem w077895 {κ : Type} (hL : v887503 α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → w523590 ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : v887503 (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (w356135.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have w464246 : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (w701703 hL.2 (hu a)).contDiffAt
  refine ⟨w721853 (c.2.1 _ (by omega)) (fun a => ⟨fun k => (w464246 a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := w853816 c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => w519081 (w943200.d n.1 x) (hh a x).1 _)
      (v681293 (hq a) (v121055 (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact w464246 a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem w247127 {f : w523590 ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (w839043 h)
omit [Fintype ι] [DecidableEq ι] in
theorem w724766 {κ : Type} [Fintype κ] (F : κ → w523590 ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem w672523 {f : w523590 ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (v681293 (D := 1) (D' := 1) (w247127 List.mem_cons_self) (w247127 List.mem_cons_self))
end

theorem w349791 {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def w456816 (s : ℝ) : ℝ := 2 / π * arctan s

theorem w663522 (s : ℝ) : |w456816 s| < 1 := by
  rw [w456816, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem w980865 {u : ℝ} (h : |u| < 1) : w456816 (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [w456816, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem w513494 {s t : ℝ} (h : w456816 s = w456816 t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev w279396 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev w632472 (g : ℕ) := w279396 g ⊕ w279396 g
variable {g : ℕ}

def w351761 (p : w279396 g) : w523590 (w632472 g) := fun t => w456816 (t (.inl p))
def v885041 (i j : Fin g) : w523590 (w632472 g) :=
  if h : i < j then fun t => w456816 (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def v153280 (l : ℕ) : w523590 (w632472 g) :=
  if h : l < g then fun t => 2 + 2 * w456816 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def w221971 (k : ℕ) : w523590 (w632472 g) := ∏ l ∈ range k, v153280 l
def w396367 (k : Fin g) : w523590 (w632472 g) := fun t => (w221971 (k + 1) t)⁻¹
def w281531 (i j : Fin g) : w523590 (w632472 g) := fun t => w639108 (fun a b => v885041 a b t) (fun k => w396367 k t) i j
def v804937 (g : ℕ) : List (w523590 (w632472 g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def v972529 (g : ℕ) : List (w523590 (w632472 g)) := (univ.toList.map fun l t => arctan (t l)) ++ v804937 g
def w556393 (g : ℕ) : List (w523590 (w632472 g)) := univ.toList.map w396367 ++ v972529 g
def w129794 (g : ℕ) : List (w523590 (w632472 g)) := (univ.toList.map fun (p : w279396 g) t => exp (-(2 * π) * w281531 p.1.1 p.1.2 t)) ++ w556393 g

theorem w095077 (k : ℕ) (t : w632472 g → ℝ) : w221971 (k + 1) t = w221971 k t * v153280 k t := congrFun (prod_range_succ _ k) t

theorem w816147 (l : ℕ) (t : w632472 g → ℝ) : 0 < v153280 l t ∧ v153280 l t ≤ 4 := by
  unfold v153280
  split_ifs with h
  · have := abs_lt.1 (w663522 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem w323637 (k : ℕ) (t : w632472 g → ℝ) : 0 < w221971 k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [w095077]; exact mul_pos ih (w816147 k t).1

theorem w839630 {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : w632472 g → ℝ) : w221971 n t ≤ 4 ^ g * w221971 k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (w323637 k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (w323637 k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [w095077, pow_succ, mul_right_comm]
    exact mul_le_mul ih (w816147 _ t).2 (w816147 _ t).1.le (mul_pos (by positivity) (w323637 k t)).le

theorem w972652 (t : w632472 g → ℝ) : w451435 (4 ^ g) fun k => w396367 k t :=
  ⟨fun _ => inv_pos.2 (w323637 _ t), fun i => (le_mul_inv_iff₀ (w323637 _ t)).2
    ((one_mul _).trans_le ((w839630 (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (w323637 _ t)).2 ((inv_mul_le_iff₀ (w323637 _ t)).2
        ((w839630 (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem w016002 {i j : Fin g} (h : j < i) : v885041 i j = fun _ => 0 := by rw [v885041, dif_neg h.not_gt, if_neg h.ne']

theorem w317477 (t : w632472 g → ℝ) : w055914 fun a b => v885041 a b t :=
  ⟨fun i => by simp [v885041], fun _ _ h => by simp only [w016002 h], fun i j => by
    unfold v885041
    split_ifs
    exacts [(w663522 _).le, by simp, by simp]⟩

theorem w775191 (l : w632472 g) : (fun t => w456816 (t l)) ∈ W (v972529 g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (w247127 (w724766 (fun l (t : w632472 g → ℝ) => arctan (t l)) l))

theorem w870149 (i j : Fin g) : v885041 i j ∈ W (v972529 g) ^ 1 := by
  unfold v885041
  by_cases h : i < j
  · rw [dif_pos h]; exact w775191 _
  · rw [dif_neg h]; exact w320738 _

theorem w217670 (k : ℕ) : w221971 k ∈ W (v972529 g) ^ k := by
  induction k with
  | zero => exact w320738 1
  | succ k ih =>
    rw [w221971, prod_range_succ]
    refine v681293 ih ?_
    unfold v153280
    split_ifs
    exacts [add_mem (w320738 2) (Submodule.smul_mem _ (2 : ℝ) (w775191 _)), w320738 1]

theorem w200088 (i j : Fin g) : w281531 i j = ∑ k, w396367 k * v885041 k i * v885041 k j := funext fun t => by simp [w281531, w639108]

theorem w566760 (i j : Fin g) : w281531 i j ∈ W (w556393 g) ^ 3 := by
  have h : ∀ a b, v885041 a b ∈ W (w556393 g) ^ 1 := fun a b => v121055 (List.subset_append_right _ (v972529 g)) (w870149 a b)
  have h' : ∀ k, w396367 k ∈ W (w556393 g) ^ 1 := fun k => w247127 (w724766 w396367 k)
  rw [w200088]
  exact sum_mem fun k _ => A.v681293 (A.v681293 (h' k) (h k i)) (h k j)

theorem w311921 (g : ℕ) : v887503 (g + 14) (w129794 g) ∧ ∀ f ∈ w129794 g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (w523590 (w632472 g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (w169297 l)
  have c1 := w077895 (L := []) (α := 0) (D := 2) (u := fun l (t : w632472 g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (w320738 1) (A.v681293 (co _ l) (co _ l)))
    (fun l t => w349791 (by nlinarith [mul_self_nonneg (t l)])) (fun _ => w672523) univ.toList
  have c2 := w077895 (L := v804937 g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (w247127 (List.mem_cons_of_mem _ (w724766 (fun l (t : w632472 g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have w915672 := w077895 (L := v972529 g) (D := g) (u := fun k : Fin g => w221971 (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (w217670 _)) (fun _ t => w349791 (w323637 _ t).ne') (fun _ => w672523) univ.toList
  have w905775 := w077895 (L := w556393 g) (u := fun (p : w279396 g) t => -(2 * π) * w281531 p.1.1 p.1.2 t) (h := exp) w915672
    (fun p => Submodule.smul_mem _ (-(2 * π)) (w566760 _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (w247127 List.mem_cons_self)) univ.toList
  exact ⟨((w356135.1 _ _ _ 0).2.2.2.2.2.2.1 w905775.1).2.1 _ (by omega), w905775.2⟩

theorem w318033 (g : ℕ) : Fintype.card (w279396 g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem w028445 (g : ℕ) : (w129794 g).length ≤ 5 * (g * g) + g := by
  have := w318033 g
  simp only [w129794, w556393, v972529, v804937, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem w885231 {D : ℕ} : W (v972529 g) ^ D ≤ W (w129794 g) ^ D :=
  v121055 fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem w786516 {t t' : w632472 g → ℝ} (hx : ∀ p, w351761 p t = w351761 p t') (hy : ∀ i j, i ≤ j → w281531 i j t = w281531 i j t') : t = t' := by
  have h1 := fun i j hij => (w792595 (w317477 t) (w972652 t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (w792595 (w317477 t') (w972652 t').pos hy i j hij)
  have h2 : ∀ i, w396367 i t = w396367 i t' := fun i => by simpa only [(w317477 t).one, (w317477 t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, w221971 k t = w221971 k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact w513494 (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [w095077, w095077, h3 i i.2.le, mul_right_inj' (w323637 _ _).ne', v153280, dif_pos i.2] at h4
    exact w513494 (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((w972652 t').pos i).ne', v885041, dif_pos (show i < j from l)] at h4
    exact w513494 h4

theorem w959180 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : w279396 g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (w570428 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |v341924 Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, w351761 p t = X p) ∧ (∀ i, w396367 i t = v341924 Y i i) ∧ ∀ i j, i ≤ j → w281531 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ v341924 Y i i ∧ v341924 Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have w579066 : ∀ i, 0 < v341924 Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then v341924 Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = v341924 Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * v341924 Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨w579066 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : w632472 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / v341924 Y p.1.1 p.1.1 / 2 - 1 else v341924 Y p.1.1 p.1.2 / v341924 Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, v153280 i t = D i / v341924 Y i i := fun i => by
    have a := div_pos (D2 i).1 (w579066 i)
    have b := (div_lt_iff₀ (w579066 i)).2 (D2 i).2
    rw [v153280, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [w980865 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, w221971 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [w095077, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, w396367 i t = v341924 Y i i := fun i => by rw [w396367, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → v885041 i j t = v341924 Y i j / v341924 Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (w579066 i).ne']; exact (w317477 t).one i
    · rw [v885041, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine w980865 ?_
      have a := abs_sub_abs_le_abs_sub (v341924 Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (w579066 i), div_lt_one (w579066 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (w570428 i j l) (d0 i).le]
  refine ⟨t, fun p => w980865 (hX p), e1, fun i j hij => ?_⟩
  rw [w281531, w323383 (w317477 t), e1, e2 i j hij, mul_div_cancel₀ _ (w579066 i).ne', w341084, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (w579066 k).ne', mul_div_assoc]

theorem w269533 {t ξ : w632472 g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (v885041 i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (w221971 (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (w281531 i j) t ξ| ≤ g * (3 * ((4 ^ g * w396367 i t) ^ 2 * Λ)) := by
  have w309973 : ∀ {f : w523590 (w632472 g)} {D}, f ∈ W (w129794 g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((w701703 (w311921 g).2 h).differentiable (by simp)) t
  have a := fun a b => w309973 (w885231 (w870149 a b))
  have b := fun k => w309973 (w247127 (List.mem_append_right _ (w724766 w396367 k)))
  have w459173 := (abs_nonneg _).trans (h1 i j)
  rw [w200088, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine w471840 _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := w519081 (w309973 (w885231 (w217670 (k + 1)))) (w349791 (w323637 (k + 1) t).ne').1 ξ
    change fderiv ℝ (w396367 k) t ξ = -(w396367 k t * w396367 k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (w972652 t).le k i l
    have g2 := (w972652 t).one i
    have w586492 := (w972652 t).pos k
    generalize 4 ^ g * w396367 i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu w573381 => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) w573381 (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ w586492.le (by nlinarith) ((w317477 t).le k i) (h1 k j))
    have w066881 := abs_le.1 (m _ _ _ w586492.le (by nlinarith) ((w317477 t).le k j) (h1 k i))
    have w894543 := abs_le.1 (m (w396367 k t * w396367 k t) (v885041 k i t * v885041 k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((w317477 t).le k i)).trans ((w317477 t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, w066881.1, w066881.2, w894543.1, w894543.2]
  · rw [w016002 l, show w396367 k * (fun _ => 0) * v885041 k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem w142818 (u y : ℝ) : cexp (2 * π * I * (w456816 u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, w456816]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end w299695.w061498
