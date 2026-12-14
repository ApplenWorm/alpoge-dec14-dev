module

public import P.M20343
public import P.M02210

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w941028 w112637 Span w728385 w405072 v171196)
export _root_.w357961.w080701 (w024786)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Span
export _root_.w357961.w080701.Span (w381257)
end w357961.w534253.w357961.w080701.Span
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w695525
open _root_.w357961 _root_.w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | w324956 (l : Λ) {j : ℕ} (hj : j ≤ n) : v893965 T E ((T l).G j E) (w901719 D n (w108402 η l j) E)
  | w433116 : v893965 T E (w647302 D n η Λ E) (w647302 D n η Λ E)
  | top : v893965 T E (w851296 W E) (w851296 W E)
def v439092 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (v893965 T E) x y}
structure w733118 (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, w478944 p η l
  w821279 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l'

variable (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n))
theorem w951780 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ v439092 T E := ⟨_, .gen (.w324956 l hj)⟩
theorem v857113 : w851296 W E ∈ v439092 T E := ⟨_, .gen .top⟩
theorem w127342 (a : Λ × Fin n → ℝ≥0) : Span (v893965 T E) (w691392 T a E)
    (w381257 Finset.univ fun q => a q • w901719 D n (w108402 η q.1 (q.2 + 1)) E) :=
  Span.w381257 fun q _ => .smul _ (.gen (.w324956 q.1 q.2.isLt))
theorem w005155 (a : Λ × Fin n → ℝ≥0) : w691392 T a E ∈ v439092 T E := ⟨_, w127342 T E a⟩
variable [W.IsDense] {E} (hE : w369767 E)
include hE
omit T in
theorem w467455 : v050344 E (w647302 D n η Λ E) :=
  (w309439 fun _ => w077428).eqv.v062926 hE
theorem v893965.v062926 {T : ∀ l : Λ, v501792 D n η l} {x y : W.M.F} (h : v893965 T E x y) : v050344 E x := by
  cases h
  exacts [((T _).w907751 _ ‹_›).eqv.v062926 hE, w467455 hE, w866599 hE.1]
theorem w021580 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : v050344 E u) :
    0 ≤ w530770 ((T l).G j E) u :=
  w398690 ((T l).w907751 j hj) ((T l).w515524 j j le_rfl hj) hE (hu.w982659 hE.1)
theorem w501604 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * v489123 η ≤ w530770 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := w504155 ((T l).w907751 j hn) (ϱ := 1) (by simpa using (T l).w862361 j hn) hE.1
    (f := id) hE (((T l).w907751 j' hj').eqv.v062926 hE)
    (w405072.1 (v171196.1 ((T l).w515524 j j' hj hj')) E hE)
  simpa [((T l).w308441 j hn E hE).2] using this
variable {T} (h : w733118 p η Λ)
include h
private theorem w494348 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : v893965 T E x y) :
    w530770 (w901719 D n (w108402 η l j) E) y ≤ w530770 ((T l).G j E) x := by
  have fix := v893965.v062926 hE hx
  have hl := h.par l l.2
  cases hx with
  | @w324956 l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with w610183 | w610183
      · exact (w762931 hE hl w610183 hj').trans_le (w501604 T hE l w610183 hj')
      · simpa only [w044525] using (w762931 hE hl w610183 hj).trans_le (w501604 T hE l w610183 hj)
    · exact (w049391 hE h.w821279 l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (w021580 T hE l hj fix)
  | w433116 => exact (w328966 hE l.2 hj).trans_le (w021580 T hE l hj fix)
  | top => rw [w642391 hE hl hj, w044525, ((T l).w308441 j hj E hE).1]
private theorem w730880 {x y x' y' : W.M.F} (hx : v893965 T E x y) (hx' : v893965 T E x' y') :
    w530770 y y' ≤ w530770 x x' := by
  cases hx with
  | w324956 l hj => exact w494348 hE h l hj hx'
  | w433116 => cases hx' with
    | w324956 l hj => simpa only [w044525] using w494348 hE h l hj .w433116
    | _ => exact le_rfl
  | top => cases hx' with
    | w324956 l hj => simpa only [w044525] using w494348 hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem w164239 : ∃ w264715, w941028 (w532075 W n E) w264715 (w604208 D E) (v893965 T E) ∧
    ∀ u : W.M.F, w610132 u → w560912.w746031 (w532075 W n E) w264715 u ∧ w530770 (w532075 W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨w224517, ⟨w763874, w943003⟩, ⟨w483171, w453553⟩, w990904, -⟩ := w802348 (D := D) hE hB
  refine ⟨_, ⟨w224517, w770315 hE, fun _ ⟨γ, hγ, e⟩ => e ▸ w990904 γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => w730880 hE h⟩,
    fun u hu => (w112637 w224517 ⟨w763874, w943003.w590214 hE.1⟩ ⟨w483171, w453553.w590214⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => w902644 _ _ i, rfl⟩, ⟨_, fun _ => w077428, rfl⟩,
    ⟨_, fun _ => w735187, (w918709 hE).symm⟩, (T _).w723925 _ ‹_› E hE, .v419109 _ _, .v419109 _ _]
variable (T) in
theorem w031901 : w062227 (v439092 T E) :=
  let ⟨_, hG, _⟩ := w164239 T hE h
  hG.w214263
theorem w768998 {x : W.M.F} (hx : x ∈ v439092 T E) : w521195 x ∧ v050344 E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := w164239 T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.w119062 hy
  refine ⟨?_, hy.w933115 (w140289 E).1 fun _ _ => v893965.v062926 hE⟩
  simpa using w623087.w252960 hG.w224517 (hG.w990904 _ (hG.w119062 hy)) (hG.w882150 hy)
    ((w309439 hγ).w252960 E hE) hk 0
variable (T)
theorem w843773 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    w530770 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * v489123 η else 0 := by
  obtain ⟨_, hG, -⟩ := w164239 T hE h
  have hl := h.par l l.2
  rw [hG.w332001 (.gen (.w324956 l hj)) (.gen (.w324956 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with w610183 | w610183
    · rw [w762931 hE hl w610183 hj', min_eq_left w610183]
    · rw [w044525, w762931 hE hl w610183 hj, min_eq_right w610183]
  · exact w049391 hE h.w821279 l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem w771580 :
    w381257 Finset.univ (fun l => (T l).G n E) ⊞₂ w647302 D n η Λ E = w851296 W E := by
  obtain ⟨_, hG, -⟩ := w164239 T hE h
  have s := (Span.w381257 (S := v893965 T E) (s := .univ) fun l _ => .gen (.w324956 l le_rfl)).box (.gen .w433116)
  rw [w490694 hE h.w821279] at s
  exact hG.w039021 s (.gen .top)
theorem w618870 (a : Λ × Fin n → ℝ≥0) : w623087 (w532075 W n E) (w691392 T a E)
    (w901719 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • w609296 η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := w164239 T hE h
  convert hG.w882150 (w127342 T E a) using 1
  rw [w660159 fun q _ => (w158565 hE (w902644 q.1 (q.2 + 1)) (a q)).symm,
    w218713 (γ := fun q => a q • w108402 η q.1 (q.2 + 1)) hE _
      fun q i => (w902644 _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, w108402, Nat.lt_add_one_iff, smul_ite]
private theorem w172619 (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ v439092 T E :=
  ⟨_, .smul _ (.gen (.w324956 q.1 q.2.isLt))⟩
theorem w952185 (a b : Λ × Fin n → ℝ≥0) :
    w691392 T (a + b) E = w691392 T a E ⊞₂ w691392 T b E := by
  simp only [w691392, Pi.add_apply, ← w224828]
  exact (w031901 T hE h).w761187 (fun q _ => w172619 T hE h a q) fun q _ => w172619 T hE h b q
theorem w092956 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    w691392 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (w031901 T hE h).w191323 (Finset.mem_univ q) (w172619 T hE h a q)
    fun q' _ e => by rw [ha q' e, w903466.v720974]
theorem w538123 {z : W.M.F} (hz : z ∈ v439092 T E) (a : Λ × Fin n → ℝ≥0) :
    w530770 z (w691392 T a E) = ∑ l, ∑ j, a (l, j) * w530770 z ((T l).G (j + 1) E) := by
  simp only [w691392, (w031901 T hE h).w667358 hz fun q _ => w172619 T hE h a q, w659468]
  exact Fintype.sum_prod_type _
private theorem w353412 (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    w530770 (w691392 T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * v489123 η) := by
  rw [w044525, w538123 T hE h (w951780 T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [w843773 T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [w843773 T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem w830504 (a b : Λ × Fin n → ℝ≥0) : w530770 (w691392 T a E) (w691392 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η := by
  simp only [w538123 T hE h (w005155 T E a), w353412 T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem w177122 (a : Λ × Fin n → ℝ≥0) :
    w530770 (w691392 T a E) (w851296 W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * v489123 η := by
  simp [w044525 _ (w851296 W E), w538123 T hE h (v857113 T E), ((T _).w308441 _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem w655635 (a : Λ × Fin n → ℝ≥0) : w762319 (w691392 T a) := by
  refine ⟨fun g E' w745764 => ?_, fun E' w745764 => (w768998 w745764 h (w005155 T E' a)).1⟩
  simp only [w691392, w093033, smul_comm g, ((T _).w907751 _ (Fin.isLt _)).eqv g E' w745764]
omit [W.IsDense] hE h
theorem w551830 (E : w131897 → ZMod (p ^ n)) : w691392 T 0 E = 0 :=
  w728385 fun _ _ => w903466.v720974 _
theorem w872667 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : w131897 → ZMod (p ^ n)) :
    w691392 T (t • a) E = t • w691392 T a E :=
  (w024786 _ _ _).trans (w660159 fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem w500992 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    w691392 T a (fun ω => β * E ω) = w691392 T a E :=
  w660159 fun q _ => by rw [(T q.1).w200134 _ q.2.isLt β E hE]
theorem w335628 (a : Λ × Fin n → ℝ≥0) {E E' : w131897 → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    w691392 T a E = w691392 T a E' :=
  w660159 fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).w145197 _ q.2.isLt E E' (e q.1 q.2 hq)]
end w357961.w534253.w357961.w080701.w695525
