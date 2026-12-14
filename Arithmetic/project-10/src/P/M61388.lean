module

public import P.M90956
public import P.M19577
public import P.M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open v747052 v747052.Sub

omit [Fintype κ] in
theorem w671664 [DecidableEq κ] {t : Matrix κ ι R} : w446596 t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem w737094 {f : κ → ι} (hf : Function.Injective f) : w446596 (w051120 R f) := by
  classical
  exact ⟨(w051120 R f).transpose, fun j j' => by rw [w619555 hf, Matrix.one_apply]⟩

theorem w611291 [DecidableEq κ] (t : Matrix κ ι R) : w446596 (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  w671664.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem v747052.Sub.w645768 {M : v747052.{u} R} {t : Matrix κ ι R} (h : w446596 t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := w671664.1 h
  exact v836588 hs U

namespace w801853

def w191653 (f : A → B) : ∀ {ι : Type} [Fintype ι], w801853 R A ι → w801853 R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @w801853.w530411 _ _ _ _ _ _ _ e e' => .w530411 (e.w191653 f) (e'.w191653 f)
  | _, _, @w801853.map _ _ _ _ _ _ _ t h e => .map t h (e.w191653 f)
  | _, _, @w801853.w636857 _ _ _ _ _ _ _ t e e' => .w636857 t (e.w191653 f) (e'.w191653 f)

variable {M : v747052.{u} R}

theorem w603351 (f : A → B) (U : B → M.Sub Unit) (e : w801853 R A ι) : (e.w191653 f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | w530411 e e' ih ih' => simp only [w191653, eval, ih, ih']
  | map t h e ih => simp only [w191653, eval, ih]
  | w636857 t e e' ih ih' => simp only [w191653, eval, ih, ih']

theorem w078826 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : w801853 R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | w530411 e e' ih ih' => exact w175913 ih ih'
  | map t _ e ih => exact v146988 t ih
  | w636857 t e e' ih ih' => exact inf_le_inf ih (v698166 t ih')

theorem v499263 (V : M.Sub Unit) (e : w801853 R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (w972527 V).symm
  | w530411 e e' ih ih' => rw [eval, ih, ih', w016701]
  | map t h e ih => rw [eval, ih, w645768 h]
  | w636857 t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (w122697.1 (w458927 t V))]

theorem w915281 (a : A) (ι : Type) [Fintype ι] : Nonempty (w801853 R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (w801853 R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (w737094 e.symm.injective)⟩
  · exact ⟨(w801853.gen a).map _ (w737094 (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.w530411 (.gen a)).map _ (w737094 (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem w148252 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : w801853 R A ι, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := w915281 (R := R) a ι
  exact ⟨e.w191653 fun _ => a, fun M U => by rw [w603351]; exact v499263 (U a) e⟩

theorem w057993 (e : w801853 R A ι) : ∃ l : List A, ∀ (M : w924590.{u} R) (U V : A → M.tov747052.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | w530411 e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.w004905]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.w112482 t _ _).trans (h M U V)⟩
  | w636857 t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.w989939 _ _ _ _).trans (add_le_add (h M U V) ((M.w623030 t _ _).trans (h' M U V)))

variable {M : w924590.{u} R}

theorem w231009 {U V : A → M.tov747052.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : w801853 R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.w057993
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem w880708 {α : Type} {l : Filter α} {U V : α → A → M.tov747052.Sub Unit}
    (h : ∀ a, M.w623087 l (fun x => U x a) fun x => V x a) (e : w801853 R A ι) :
    M.w623087 l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.w057993
  refine .w848808 ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem w242316 {M : v747052.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : w801853 R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (w972527 _).trans_le hx
  | w530411 e e' ih ih' => exact (ih.and ih').mono fun x hx => (w016701 _).trans_le (w175913 hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (w645768 ht _).symm.trans_le (v146988 t hx)
  | w636857 t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((w122697.1 (w458927 t _)).trans (v698166 t hx.2))
end w801853

theorem w924590.w036450 (M : w924590.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : w446596 (Matrix.fromRows k p)) {P : M.tov747052.Sub ι} {V : M.tov747052.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ v663963 k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (w645768 h V).symm.trans_le (v146988 _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (w051120 R Sum.inl) = P.map k := by
    rw [Sub.v708928, w079189]; rfl
  have w441061 : P.map (Matrix.fromRows k p) ⊓ v663963 (w051120 R Sum.inl) ⊥ =
      ((P ⊓ v663963 k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← w394889, Sub.v915491, w079189, Sub.v708928, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine w998530 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [w668979, w668979, w237600, show v089970 M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.w865360 (w051120 R Sum.inl) hle, hfst, w645768 (w737094 Sum.inl_injective), w441061,
    M.v817723 (Matrix.fromRows 0 1), w485331 hsplit]

end w357961
