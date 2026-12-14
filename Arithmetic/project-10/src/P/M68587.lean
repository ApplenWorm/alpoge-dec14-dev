module

public import P.M83477
public import P.M02210

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w695525
open w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | w324956 (l : Λ) {j : ℕ} (hj : j ≤ n) : v893965 T E ((T l).G j E) (w901719 D n (w108402 η l j) E)
  | w433116 : v893965 T E (w647302 D n η Λ E) (w647302 D n η Λ E)
  | top : v893965 T E (w851296 W E) (w851296 W E)
def v439092 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (v893965 T E) x y}
structure w733118 (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, w478944 p η l
  w821279 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l'

variable (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n))
theorem w951780 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ v439092 T E := ⟨_, .gen (.w324956 l hj)⟩
theorem v857113 : w851296 W E ∈ v439092 T E := ⟨_, .gen .top⟩
theorem w127342 (a : Λ × Fin n → ℝ≥0) : Span (v893965 T E) (w691392 T a E)
    (w381257 Finset.univ fun q => a q • w901719 D n (w108402 η q.1 (q.2 + 1)) E) :=
  Span.w381257 fun q _ => .smul _ (.gen (.w324956 q.1 q.2.2))
theorem w005155 (a : Λ × Fin n → ℝ≥0) : w691392 T a E ∈ v439092 T E := ⟨_, w127342 T E a⟩

variable [W.IsDense] {E} (hE : w369767 E)
include hE
omit T in
theorem w467455 : v050344 E (w647302 D n η Λ E) := (w309439 fun _ => w077428).eqv.v062926 hE
theorem v893965.v062926 {T : ∀ l : Λ, v501792 D n η l} {x y : W.M.F} (h : v893965 T E x y) : v050344 E x := by
  cases h with
  | w324956 l hj => exact ((T l).w907751 _ hj).eqv.v062926 hE
  | w433116 => exact w467455 hE
  | top => exact w866599 hE.1

theorem w021580 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : v050344 E u) : 0 ≤ w530770 ((T l).G j E) u :=
  w398690 ((T l).w907751 j hj) ((T l).w515524 j j le_rfl hj) hE (hu.w982659 hE.1)
theorem w501604 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * v489123 η ≤ w530770 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := w504155 (ϱ := 1) ((T l).w907751 j hn) (by simpa using (T l).w862361 j hn) hE.1 (f := id) hE
    (((T l).w907751 j' hj').eqv.v062926 hE) (w405072.1 (v171196.1 ((T l).w515524 j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).w308441 j hn E hE).2] at this

variable {T} (h : w733118 p η Λ)
include h
private theorem w494348 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : v893965 T E x y) :
    w530770 (w901719 D n (w108402 η l j) E) y ≤ w530770 ((T l).G j E) x := by
  have fix := hx.v062926 hE
  cases hx with
  | w433116 => exact (w328966 hE l.2 hj).trans_le (w021580 T hE l hj fix)
  | top => rw [w642391 hE (h.par l l.2) hj, w044525, ((T l).w308441 j hj E hE).1]
  | @w324956 l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with w610183 | w610183
      · exact (w762931 hE (h.par l l.2) w610183 hj').trans_le (w501604 T hE l w610183 hj')
      · rw [w044525, w044525 ((T l).G j E)]
        exact (w762931 hE (h.par l l.2) w610183 hj).trans_le (w501604 T hE l w610183 hj)
    · exact (w049391 hE h.w821279 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (w021580 T hE l hj fix)

private theorem w730880 {x y x' y' : W.M.F} (hx : v893965 T E x y) (hx' : v893965 T E x' y') : w530770 y y' ≤ w530770 x x' := by
  cases hx with
  | w324956 l hj => exact w494348 hE h l hj hx'
  | w433116 =>
    cases hx' with
    | w324956 l hj => rw [w044525, w044525 (w647302 D n η Λ E)]; exact w494348 hE h l hj .w433116
    | w433116 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | w324956 l hj => rw [w044525, w044525 (w851296 W E)]; exact w494348 hE h l hj .top
    | w433116 => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem w164239 : ∃ w264715, w941028 (w532075 W n E) w264715 (w604208 D E) (v893965 T E) ∧
    ∀ u : W.M.F, w610132 u → w560912.w746031 (w532075 W n E) w264715 u ∧ w530770 (w532075 W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨w224517, w596062, w204261, w990904, -⟩ := w802348 (D := D) hE hB
  refine ⟨w735784 W n B E, ⟨w224517, w770315 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => w730880 hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact w990904 γ hγ
  · cases hx with
    | w324956 l hj => exact ⟨_, w902644 l _, rfl⟩
    | w433116 => exact ⟨_, fun _ => w077428, rfl⟩
    | top => exact ⟨_, fun _ => w735187, (w918709 hE).symm⟩
  · cases hx with
    | w324956 l hj => exact (T l).w723925 _ hj E hE
    | w433116 => exact w623087.v419109 _ _
    | top => exact w623087.v419109 _ _
  · have := w112637 w224517 ⟨w596062.1, w596062.2.w590214 hE.1⟩ ⟨w204261.1, w204261.2.w590214⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem w031901 : w062227 (v439092 T E) :=
  let ⟨_, G, _⟩ := w164239 T hE h
  G.w214263

theorem w768998 {x : W.M.F} (hx : x ∈ v439092 T E) : w521195 x ∧ v050344 E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := w164239 T hE h
  refine ⟨?_, hx.w933115 (w140289 E).1 fun _ _ hS => hS.v062926 hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.w119062 hx
  simpa using (G.w882150 hx).w252960 G.w224517 (G.w990904 _ (G.w119062 hx)) ((w309439 hγ).w252960 E hE) inv 0

variable (T)
theorem w843773 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    w530770 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * v489123 η else 0 := by
  obtain ⟨_, G, -⟩ := w164239 T hE h
  rw [G.w332001 (.gen (.w324956 l hj)) (.gen (.w324956 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with w610183 | w610183
    · rw [w762931 hE (h.par l l.2) w610183 hj', min_eq_left w610183]
    · rw [w044525, w762931 hE (h.par l l.2) w610183 hj, min_eq_right w610183]
  · exact w049391 hE h.w821279 l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem w771580 : w381257 Finset.univ (fun l => (T l).G n E) ⊞₂ w647302 D n η Λ E = w851296 W E := by
  obtain ⟨_, G, -⟩ := w164239 T hE h
  refine G.w039021 ?_ (.gen .top)
  rw [← w490694 (D := D) hE h.w821279]
  exact .box (Span.w381257 fun l _ => .gen (.w324956 l le_rfl)) (.gen .w433116)

theorem w618870 (a : Λ × Fin n → ℝ≥0) : w623087 (w532075 W n E) (w691392 T a E)
    (w901719 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • w609296 η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := w164239 T hE h
  have := G.w882150 (w127342 T E a)
  simp only [← w158565 hE (w902644 _ _)] at this
  rw [w218713 hE _ (γ := fun q : Λ × Fin n => a q • w108402 η q.1 (q.2 + 1)) fun q i =>
    (w902644 _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, w108402, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem w172619 (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ v439092 T E :=
  (w031901 T hE h).smul _ _ (w951780 T E q.1 q.2.2)
theorem w952185 (a b : Λ × Fin n → ℝ≥0) : w691392 T (a + b) E = w691392 T a E ⊞₂ w691392 T b E := by
  rw [w691392, w691392, w691392,
    ← (w031901 T hE h).w761187 (fun q _ => w172619 T hE h a q) fun q _ => w172619 T hE h b q]
  exact w660159 fun q _ => (w224828 _ _ _).symm
theorem w092956 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    w691392 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (w031901 T hE h).w191323 (Finset.mem_univ q) (w172619 T hE h a q) fun q' _ e => by
    rw [ha q' e, w903466.v720974]
theorem w538123 {z : W.M.F} (hz : z ∈ v439092 T E) (a : Λ × Fin n → ℝ≥0) :
    w530770 z (w691392 T a E) = ∑ l, ∑ j, a (l, j) * w530770 z ((T l).G (j + 1) E) := by
  rw [w691392, (w031901 T hE h).w667358 hz fun q _ => w172619 T hE h a q, Fintype.sum_prod_type]
  simp only [w659468]
theorem w830504 (a b : Λ × Fin n → ℝ≥0) : w530770 (w691392 T a E) (w691392 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η := by
  rw [w044525, w538123 T hE h (w005155 T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [w044525, w538123 T hE h (w951780 T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [w843773 T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [w843773 T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem w177122 (a : Λ × Fin n → ℝ≥0) :
    w530770 (w691392 T a E) (w851296 W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * v489123 η := by
  rw [w044525, w538123 T hE h (v857113 T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).w308441 _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem w655635 (a : Λ × Fin n → ℝ≥0) : w762319 (w691392 T a) where
  eqv g E hE := by
    rw [w691392, w093033]
    exact w660159 fun q _ => by rw [smul_comm, ((T q.1).w907751 _ q.2.2).eqv g E hE]
  w252960 E hE := (w768998 hE h (w005155 T E a)).1

omit [W.IsDense] hE h
theorem w551830 (E : w131897 → ZMod (p ^ n)) : w691392 T 0 E = 0 := w728385 fun _ _ => w903466.v720974 _
theorem w872667 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : w131897 → ZMod (p ^ n)) : w691392 T (t • a) E = t • w691392 T a E := by
  rw [w691392, w691392, w024786]
  exact w660159 fun q _ => mul_smul _ _ _
theorem w500992 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    w691392 T a (fun ω => β * E ω) = w691392 T a E :=
  w660159 fun q _ => by rw [(T q.1).w200134 _ q.2.2 β E hE]
theorem w335628 (a : Λ × Fin n → ℝ≥0) {E E' : w131897 → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    w691392 T a E = w691392 T a E' :=
  w660159 fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, w903466.v720974, w903466.v720974]
    · rw [(T q.1).w145197 _ q.2.2 E E' (e q.1 q.2 h0)]

end w357961.w080701.w695525
