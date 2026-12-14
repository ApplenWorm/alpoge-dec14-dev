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

private theorem w506354 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : w446596 v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem w589299 {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : w446596 v ↔ Function.Surjective (v089970 R v) := by
  classical
  rw [w506354]
  refine ⟨fun ⟨s, hs⟩ y => ⟨v089970 R s y, by rw [w240270, hs, v834731]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, w830422, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem w446596.w270753 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : w446596 t) : w446596 (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem w446596.v645221 {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : w446596 (Matrix.fromRows k p)) : w446596 k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R}

def Sub.v814383 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.v345744 (fun j => v j i) (U i)

theorem Sub.w579179 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.v814383 v U = (Sub.v361912 U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.v814383, Sub.w797022, Finset.sup_univ_eq_iSup]
  exact w289466.w191203 v U
theorem Sub.v042817 {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.v814383 v U).map p = Sub.v814383 (p * v) U := by
  rw [w579179, w579179]
  exact v708928 p _ _

private theorem Sub.w330917 {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.v361912 U).map t = Sub.v814383 (Matrix.of fun r j => t r ((), j)) U := by
  rw [w579179]; rfl
end v747052

theorem w322504.w497050 {R : Type} [CommRing R] {M : w322504.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (v747052.Sub.v814383 v U : M.Sub ρ) = ⨆ i, v747052.Sub.v345744 (fun j => v j i) (U i) := by
  rw [v747052.Sub.w579179]
  exact (w322504.w191203 v U).symm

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
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open w545443 in
private theorem w756613.w777560 {ι : Type} [Fintype ι] (w : w756613 R A ι) : ∃ d : w294455 R (Option A) ι,
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [w756613.eval, w294455.w241943]⟩
  | bot ι => exact ⟨.v906890 ι, fun M U => by simp [w756613.eval, w294455.w072148]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.w636857 1 d', fun M U => by simp [w756613.eval, w294455.w912192, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.v479243 d', fun M U => by simp [w756613.eval, w294455.w325544, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [w756613.eval, w294455.v803917, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(w294455.pow none _).w636857 t d, fun M U => by
      simp [w756613.eval, w294455.w912192, w294455.v313462, hd]⟩

open w545443 in
private theorem w801853.w777560 {ι : Type} [Fintype ι] (e : w801853 R A ι) : ∃ d : w294455 R A ι, d.w446596 ∧
    ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, w294455.w542183 a, fun M U => by simp [w801853.eval, w294455.w241943]⟩
  | w530411 _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.w530411 d', o.w530411 o', fun M U => by simp [w801853.eval, w294455.w571995, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (w589299.1 ht), fun M U => by
      simp [w801853.eval, w294455.v803917, hd]⟩
  | w636857 t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.w636857 t d', o.w636857 t o', fun M U => by
      simp [w801853.eval, w294455.w912192, hd, hd']⟩

theorem w756613.v666667 {ι : Type} [Fintype ι] (w : w756613 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
        w.eval U = (v747052.Sub.v361912 (fun j => (a j).elim ⊤ U) ⊓ v747052.Sub.v663963 k ⊥).map p := by
  obtain ⟨d, hd⟩ := w756613.w777560.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := w545443.w294455.v145570.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem w801853.v666667 {ι : Type} [Fintype ι] (e : w801853 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      w446596 (Matrix.fromRows k p) ∧ ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
        e.eval U = (v747052.Sub.v361912 (fun j => U (a j)) ⊓ v747052.Sub.v663963 k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := w801853.w777560.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := w545443.w294455.v145570.{u} d
  exact ⟨n, m, a, k, p, w589299.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem w756613.w172082 {ι : Type} [Fintype ι] (w : w756613 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : w322504.{u} R) (U : A → M.Sub Unit), w322504.w553964 (M := M) (w.eval U) =
        w322504.w553964 (M := M) (v747052.Sub.v814383 v fun j => (a j).elim ⊤ U) -
          w322504.w553964 (M := M) (v747052.Sub.v814383 v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w756613.v666667.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.tov747052 U, w545443.w409253, v747052.Sub.w330917, v747052.Sub.w330917]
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

private theorem w191230 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊓ b) (a' ⊓ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w899867 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [w919496.w654087 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), w919496.w899867 a a' b]
private theorem w725146 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊔ b) (a' ⊔ b') ≤ w919496.v560712 a a' + w919496.v560712 b b' := by
  have h := w919496.w886451 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [w919496.w654087 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), w919496.w886451 a a' b]

theorem w756613.v251619 {ι : Type} [Fintype ι] (w : w756613 R A ι) : ∃ (l : List A), ∀ (M : w322504.{u} R)
    (U V : A → M.Sub Unit), w919496.v560712 (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => w919496.v560712 (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [w756613.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [w756613.eval, w919496.w445792]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (w191230 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (w725146 _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (w322504.w922967 t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (w322504.w362001 t _ _).trans (hl M U V)⟩
theorem w622185 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : v747052.{u} ℚ) (U : κ → M.Sub Unit), v747052.Sub.v814383 v U = v747052.Sub.v814383 (w837720 ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [v747052.Sub.v345744, v747052.Sub.v345744, ← v747052.Sub.w583701 hd]
  congr 1; ext j u; simp [hz]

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
  | w530411 _ _ h h' => exact N.w529293 _ h _ h'
  | map t ht _ h => exact w252729 N ht h
  | w636857 t _ _ h h' => exact N.w911396 t _ h _ h'
theorem w119062 {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (w573381 : w446596 v)
    {U : κ → N.tov747052.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : v747052.Sub.v814383 v U ∈ N.L ρ := by
  rw [v747052.Sub.w579179]
  refine w252729 N ?_ (w760036 hU)
  obtain ⟨s, hs⟩ := w573381
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def v893965 (U : A → N.tov747052.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : w801853 R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end w738040

theorem w801853.w124104 {ι : Type} [Fintype ι] (e : w801853 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      w446596 v ∧ w446596 v' ∧ ∀ (N : w738040.{u} R) (U : A → N.tov747052.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.w907786 (e.eval U) = N.w907786 (v747052.Sub.v814383 v fun j => U (a j)) - N.w907786 (v747052.Sub.v814383 v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := w801853.v666667.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.w270753, ho.v645221.w270753, fun N U hU => ?_⟩
  have hS := w738040.w119062 N ho.w270753 fun j => hU (a j)
  rw [← v747052.Sub.w330917] at hS
  rw [h N.tov747052 U, w545443.w658716 N _ k p hS, v747052.Sub.w330917,
    v747052.Sub.w330917]
theorem w801853.w819844 (N N' : w738040.{u} R) (U : A → N.tov747052.Sub Unit) (U' : A → N'.tov747052.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), w446596 v →
      N'.w907786 (v747052.Sub.v814383 v fun j => U' (a j)) = c * N.w907786 (v747052.Sub.v814383 v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : w801853 R A ι) : N'.w907786 (e.eval U') = c * N.w907786 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : w801853 R A ι, N'.w907786 (f.eval U') = c * N.w907786 (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', w573381, hv', hf⟩ := w801853.w124104.{u} f
    rw [hf N U hU, hf N' U' hU', h v a w573381, h v' a hv', mul_sub]
  have r : ∀ (N : w738040.{u} R) (V : A → N.tov747052.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.w907786 (e.eval V) - N.w907786 ((w801853.w636857 1 e e').eval V)) := fun N V hV => by
    simp only [w801853.eval, v747052.Sub.w814341]
    exact w738040.w903916 ⟨_, N.v132512 hV e⟩ ⟨_, N.v132512 hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end w357961
