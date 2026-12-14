module

public import P.M84332
import P.M96151
import P.M47759
import P.M48915

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

abbrev w837720 (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def w446596 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem w506354 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    w446596 v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem w589299 {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : w446596 v ↔ Function.Surjective (v089970 R v) := by
  classical
  exact w506354.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem w446596.w270753 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : w446596 t) : w446596 (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem w446596.v645221 {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : w446596 (Matrix.fromRows k p)) : w446596 k :=
  w589299.2 fun y =>
    let ⟨x, hx⟩ := w589299.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((w668979 k p x).symm.trans hx)).1⟩

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R}

def Sub.v814383 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.v345744 (fun j => v j i) (U i)

theorem Sub.w579179 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.v814383 v U = (Sub.v361912 U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.w797022 ..).trans (Finset.sup_univ_eq_iSup _)).trans (w289466.w191203 v U))
theorem Sub.v042817 {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.v814383 v U).map p = Sub.v814383 (p * v) U := by
  rw [Sub.w579179, Sub.w579179]
  exact Sub.v708928 ..
private theorem Sub.w330917 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.v361912 U).map t = Sub.v814383 (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.w579179 (Matrix.of fun r j => t r ((), j)) U).symm
end v747052

theorem w322504.w497050 {R : Type} [CommRing R] {M : w322504.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (v747052.Sub.v814383 v U : M.Sub ρ) = ⨆ i, v747052.Sub.v345744 (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive w756613 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : w756613 R A Unit
  | bot (ι : Type) [Fintype ι] : w756613 R A ι
  | inf {ι : Type} [Fintype ι] (w w' : w756613 R A ι) : w756613 R A ι
  | sup {ι : Type} [Fintype ι] (w w' : w756613 R A ι) : w756613 R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : w756613 R A ι) : w756613 R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : w756613 R A κ) : w756613 R A ι

inductive w801853 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : w801853 R A Unit
  | w530411 {ι κ : Type} [Fintype ι] [Fintype κ] (e : w801853 R A ι) (e' : w801853 R A κ) : w801853 R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : w446596 t) (e : w801853 R A ι) : w801853 R A κ
  | w636857 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : w801853 R A ι) (e' : w801853 R A κ) :
      w801853 R A ι

variable {R : Type} [CommRing R] {A : Type}

def w756613.eval {M : v747052.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], w756613 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @w756613.bot _ _ _ _ _ => ⊥
  | _, _, @w756613.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @w756613.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @w756613.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @w756613.comap _ _ _ _ _ _ _ t w => (w.eval U).v663963 t

def w801853.eval {M : v747052.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], w801853 R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @w801853.w530411 _ _ _ _ _ _ _ e e' => (e.eval U).w530411 (e'.eval U)
  | _, _, @w801853.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @w801853.w636857 _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).v663963 t

theorem v747052.w074639 {M : v747052.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    v747052.v968609 (Set.range U) ι S ↔ ∃ w : w756613 R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem w756613.w777560 {ι : Type} [Fintype ι] (w : w756613 R A ι) : ∃ d : w545443.w294455 R (Option A) ι,
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [w545443.w294455.w241943]; rfl⟩
  | bot ι => exact ⟨.v906890 ι, fun M U => by rw [w545443.w294455.w072148]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.w636857 1 d', fun M U => by rw [w545443.w294455.w912192, v747052.Sub.w814341, w756613.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.v479243 d', fun M U => by rw [w545443.w294455.w325544, w756613.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [w545443.w294455.v803917, w756613.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(w545443.w294455.pow none _).w636857 t d, fun M U => by
      rw [w545443.w294455.w912192, w545443.w294455.v313462, Option.elim_none, v747052.Sub.w594939, top_inf_eq, w756613.eval, hd]⟩

private theorem w801853.w777560 {ι : Type} [Fintype ι] (e : w801853 R A ι) : ∃ d : w545443.w294455 R A ι, d.w446596 ∧
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, w545443.w294455.w542183 a, fun M U => by rw [w545443.w294455.w241943]; rfl⟩
  | w530411 _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.w530411 d', h.w530411 h', fun M U => by rw [w545443.w294455.w571995, w801853.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (w589299.1 ht), fun M U => by rw [w545443.w294455.v803917, w801853.eval, hd]⟩
  | w636857 t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.w636857 t d', h.w636857 t h', fun M U => by rw [w545443.w294455.w912192, w801853.eval, hd, hd']⟩

theorem w756613.v666667 {ι : Type} [Fintype ι] (w : w756613 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
        w.eval U = (v747052.Sub.v361912 (fun j => (a j).elim ⊤ U) ⊓ v747052.Sub.v663963 k ⊥).map p :=
  let ⟨d, hd⟩ := w.w777560
  let ⟨n, m, a, k, p, _, h⟩ := d.v145570
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem w801853.v666667 {ι : Type} [Fintype ι] (e : w801853 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      w446596 (Matrix.fromRows k p) ∧ ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
        e.eval U = (v747052.Sub.v361912 (fun j => U (a j)) ⊓ v747052.Sub.v663963 k ⊥).map p :=
  let ⟨d, w069986, hd⟩ := e.w777560
  let ⟨n, m, a, k, p, surj, h⟩ := d.v145570
  ⟨n, m, a, k, p, w589299.2 (surj w069986), fun M U => (hd M U).trans (h M U)⟩

theorem w756613.w172082 {ι : Type} [Fintype ι] (w : w756613 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : w322504.{u} R) (U : A → M.Sub Unit), w322504.w553964 (M := M) (w.eval U) =
        w322504.w553964 (M := M) (v747052.Sub.v814383 v fun j => (a j).elim ⊤ U) -
          w322504.w553964 (M := M) (v747052.Sub.v814383 v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.v666667
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, w545443.w409253, v747052.Sub.w330917, v747052.Sub.w330917]
theorem w756613.w727262 {I : Type*} (l : Filter I) (M : I → w322504.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : w322504.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => w322504.w553964 (M := M i) (v747052.Sub.v814383 v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (w322504.w553964 (M := N) (v747052.Sub.v814383 v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : w756613 R A ι) :
    Tendsto (fun i => w322504.w553964 (M := M i) (w.eval (U i))) l (𝓝 (w322504.w553964 (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := w756613.w172082.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem w756613.v251619 {ι : Type} [Fintype ι] (w : w756613 R A ι) : ∃ (l : List A), ∀ (M : w322504.{u} R)
    (U V : A → M.Sub Unit), w919496.v560712 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => w919496.v560712 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [w756613.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (w919496.w445792 _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (w919496.w654087 _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((w919496.w899867 ..).trans (h ..)) ?_)
    rw [w756613.eval, inf_comm, inf_comm (w.eval V)]
    exact (w919496.w899867 ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (w919496.w654087 _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((w919496.w886451 ..).trans (h ..)) ?_)
    rw [w756613.eval, sup_comm, sup_comm (w.eval V)]
    exact (w919496.w886451 ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (w322504.w922967 ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (w322504.w362001 ..).trans (h ..)⟩
theorem w622185 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : v747052.{u} ℚ) (U : κ → M.Sub Unit), v747052.Sub.v814383 v U = v747052.Sub.v814383 (w837720 ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [v747052.Sub.w579179, v747052.Sub.w579179, ← v747052.Sub.w583701 unit (fun j p => w837720 ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace w738040
variable (N : w738040.{u} R)
private theorem w252729 {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : w446596 t)
    {S : N.tov747052.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := w506354.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem v132512 {U : A → N.tov747052.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : w801853 R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | w530411 _ _ a b => exact N.w529293 _ a _ b
  | map t ht _ a => exact N.w252729 ht a
  | w636857 t _ _ a b => exact N.w911396 t _ a _ b
theorem w119062 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (w573381 : w446596 v)
    {U : κ → N.tov747052.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : v747052.Sub.v814383 v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := w573381
  rw [v747052.Sub.w579179]
  refine N.w252729 (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (w760036 hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def v893965 (U : A → N.tov747052.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : w801853 R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end w738040

theorem w801853.w124104 {ι : Type} [Fintype ι] (e : w801853 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      w446596 v ∧ w446596 v' ∧ ∀ (N : w738040.{u} R) (U : A → N.tov747052.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.w907786 (e.eval U) = N.w907786 (v747052.Sub.v814383 v fun j => U (a j)) - N.w907786 (v747052.Sub.v814383 v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, w069986, h⟩ := e.v666667
  refine ⟨n, m, a, _, _, w069986.w270753, w069986.v645221.w270753, fun N U hU => ?_⟩
  rw [h, w545443.w658716 N _ k p (N.w252729 w069986 (w738040.w760036 fun j => hU (a j))),
    v747052.Sub.w330917, v747052.Sub.w330917]
theorem w801853.w819844 (N N' : w738040.{u} R) (U : A → N.tov747052.Sub Unit) (U' : A → N'.tov747052.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), w446596 v →
      N'.w907786 (v747052.Sub.v814383 v fun j => U' (a j)) = c * N.w907786 (v747052.Sub.v814383 v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : w801853 R A ι) : N'.w907786 (e.eval U') = c * N.w907786 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have w907786 : ∀ e : w801853 R A ι, N'.w907786 (e.eval U') = c * N.w907786 (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', w573381, hv', value⟩ := e.w124104
    rw [value N U hU, value N' U' hU', h v a w573381, h v' a hv', mul_sub]
  have rel : ∀ (P : w738040.{u} R) (V : A → P.tov747052.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.w907786 (e.eval V) - P.w907786 ((e.w636857 1 e').eval V)) := fun P V hV => by
    rw [w801853.eval, v747052.Sub.w814341]
    exact w738040.w903916 ⟨_, P.v132512 hV e⟩ ⟨_, P.v132512 hV e'⟩
  refine ⟨w907786 e, ?_⟩
  rw [rel N U hU, rel N' U' hU', w907786, w907786, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end w357961
