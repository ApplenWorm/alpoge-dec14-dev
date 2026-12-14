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
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem w737094 {f : κ → ι} (hf : Function.Injective f) : w446596 (w051120 R f) := by
  classical exact w671664.2 ⟨_, w619555 hf⟩

theorem w611291 [DecidableEq κ] (t : Matrix κ ι R) : w446596 (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  w671664.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem v747052.Sub.w645768 {M : v747052.{u} R} {t : Matrix κ ι R} (h : w446596 t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := w671664.1 h
  exact v836588 hs U

private theorem w623030 (M : w924590.{u} R) (t : Matrix κ ι R) (B B' : M.tov747052.Sub κ) :
    M.rel (B.v663963 t) (B'.v663963 t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.v663963 t) B', ← M.w899563 B B']
  exact M.w473026 (sup_le_sup_right (v142627 t B) _) _

namespace w801853
def w191653 (f : A → B) : ∀ {ι : Type} [Fintype ι], w801853 R A ι → w801853 R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @w801853.w530411 _ _ _ _ _ _ _ e e' => .w530411 (e.w191653 f) (e'.w191653 f)
  | _, _, @w801853.map _ _ _ _ _ _ _ t h e => .map t h (e.w191653 f)
  | _, _, @w801853.w636857 _ _ _ _ _ _ _ t e e' => .w636857 t (e.w191653 f) (e'.w191653 f)

variable {M : v747052.{u} R}
theorem w603351 (f : A → B) (U : B → M.Sub Unit) (e : w801853 R A ι) : (e.w191653 f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [w191653, eval, Function.comp_apply, *]

theorem w078826 {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : w801853 R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | w530411 _ _ ih ih' => exact Sub.w175913 ih ih'
  | map t _ _ ih => exact Sub.v146988 t ih
  | w636857 t _ _ ih ih' => exact inf_le_inf ih (Sub.v698166 t ih')

theorem v499263 (V : M.Sub Unit) (e : w801853 R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (w972527 V).symm
  | w530411 _ _ ih ih' => simp only [eval, ih, ih', w016701]
  | map t h _ ih =>
    simp only [eval, ih]
    exact v747052.Sub.w645768 h V
  | w636857 t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.w122697.1 (w458927 t V))

private theorem w145934 (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : w801853 R A ι, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : w801853 R A κ, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (w737094 hf) e, fun M U => by
    simp only [eval, he]
    exact v747052.Sub.w645768 (w737094 hf) _⟩

theorem w148252 (a : A) (ι : Type) [Fintype ι] :
    ∃ e : w801853 R A ι, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : w801853 R A ι, ∀ (M : v747052.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (w145934 a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (w972527 _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact w145934 a e.symm.injective h
  · refine w145934 a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.w530411 (.gen a), fun M U => ?_⟩
    simp only [eval, he, w016701, w972527]

theorem w915281 (a : A) (ι : Type) [Fintype ι] : Nonempty (w801853 R A ι) :=
  (w148252.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem w057993 (e : w801853 R A ι) : ∃ l : List A, ∀ (M : w924590.{u} R) (U V : A → M.tov747052.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | w530411 _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.w004905, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.w399684]
    exact M.w895721 _ le_sup_left
  | w636857 t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.w989939 _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((w623030 M t _ _).trans (hl' M U V))

variable {M : w924590.{u} R}
theorem w231009 {U V : A → M.tov747052.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : w801853 R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := w057993 e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem w880708 {α : Type} {l : Filter α} {U V : α → A → M.tov747052.Sub Unit}
    (h : ∀ a, M.w623087 l (fun x => U x a) fun x => V x a) (e : w801853 R A ι) :
    M.w623087 l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := w057993 e
  refine w924590.w623087.w848808 ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem w242316 {M : v747052.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : w801853 R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, w972527] using h a
  | w530411 _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (w016701 _).trans_le (Sub.w175913 hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (v747052.Sub.w645768 ht _).symm.trans_le (Sub.v146988 t hx)
  | w636857 t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.w122697.1 (w458927 t _)).trans (Sub.v698166 t hx.2))
end w801853

theorem w924590.w036450 (M : w924590.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : w446596 (Matrix.fromRows k p)) {P : M.tov747052.Sub ι} {V : M.tov747052.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ v663963 k ⊥).map p) (V.pow κ) := by
  classical
  have hk : w051120 R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [w079189]
  have hp : w051120 R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [w079189]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (v747052.Sub.w645768 h V).symm.trans_le (Sub.v146988 _ hV)
  set K := v663963 (w051120 R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.tov747052.Sub μ)
  have w441061 : K ⊓ v663963 (w051120 R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.v860310.2 <| funext fun j => by
      rw [v695908, w004256, w004256, Sub.v860310, Sub.v860310] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (w051120 R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.v146988 _ inf_le_left).trans (w458927 _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨v998217.2 fun j => ?_, w004256.2 (Sub.v860310.2 rfl)⟩,
      by rw [w120907]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, v998217.1 hy i]
  rw [M.w865360 (w051120 R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.v708928, hk,
    v747052.Sub.w645768 (w737094 Sum.inl_injective)]
  congr 1
  rw [M.v518576 (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.w697291 (w051120 R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans w441061.le)),
    ← Sub.w394889, Sub.v915491, hk, Sub.v708928, hp, hV']

end w357961
