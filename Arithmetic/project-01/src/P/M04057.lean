import P.M74378
set_option autoImplicit false
noncomputable section
namespace w419881.w577899
open MvPolynomial Filter w848704 w957154.A
variable {ι : Type} [Fintype ι] {U Z : Set (ι → ℂ)}

def w554971 (Z : Set (ι → ℂ)) : Ideal (v921748 ι) := ⨅ x ∈ Z, RingHom.ker (eval x)
omit [Fintype ι] in
theorem w567991 {A : v921748 ι} : A ∈ w554971 Z ↔ ∀ x ∈ Z, eval x A = 0 := by simp only [w554971, Ideal.mem_iInf, RingHom.mem_ker]

omit [Fintype ι] in
theorem w331058 {b : ℕ} (h : w779472 b U Z) : v556251 U Z := by
  obtain ⟨A, -, e⟩ := h
  exact ⟨Set.range A, e.trans (Set.ext fun x => and_congr_right fun _ => (Set.forall_mem_range (p := fun B => eval x B = 0)).symm)⟩

theorem w227492 (h : v556251 U Z) : ∀ᶠ b in atTop, w779472 b U Z := by
  obtain ⟨T, e⟩ := h
  obtain ⟨S, hS⟩ : (Ideal.span T).FG := IsNoetherian.noetherian _
  filter_upwards [eventually_ge_atTop S.card, eventually_ge_atTop (S.sup totalDegree)] with b h1 h2
  refine ⟨fun i => if h : (i : ℕ) < S.card then (S.equivFin.symm ⟨i, h⟩).1 else 0, fun i => ?_, e.trans (Set.ext fun x => and_congr_right fun _ =>
    ⟨fun h i => ?_, fun h A hA => ?_⟩)⟩
  · dsimp only
    split_ifs with h
    · exact (Finset.le_sup (f := totalDegree) (S.equivFin.symm ⟨i, h⟩).2).trans h2
    · simp
  · dsimp only
    split_ifs with h'
    · exact (Ideal.span_le (I := RingHom.ker (eval x))).2 h (hS.le (Ideal.subset_span (S.equivFin.symm ⟨i, h'⟩).2))
    · exact map_zero _
  · refine (Ideal.span_le (I := RingHom.ker (eval x))).2 (fun B hB => ?_) (hS.ge (Ideal.subset_span hA))
    have := h ⟨S.equivFin ⟨B, hB⟩, (S.equivFin ⟨B, hB⟩).2.trans_le h1⟩
    simpa using this

theorem w843639 (w102498 : w999032) (op : ∀ x ∈ U, ∃ g : v921748 ι, eval x g ≠ 0 ∧ ∀ y, eval y g ≠ 0 → y ∈ U) (h : w508020 U Z) : ∀ᶠ b in atTop, w779472 b U Z ∧ w346320 b Z := by
  refine (w227492 h.1).and ?_
  obtain ⟨⟨T, e⟩, ⟨x, hx⟩, pr⟩ := h
  obtain ⟨g, w586492, hg⟩ := op x (e.le hx).1
  refine w102498 ι (w554971 Z) Z ⟨fun t => ?_, fun {A B} m => (pr A B (w567991.1 m)).imp w567991.2 w567991.2⟩ (fun y hy A m => w567991.1 m y hy)
    (mem_iInf_of_mem g (mem_iInf_of_mem (fun m => w586492 (w567991.1 m x hx)) fun y hy =>
      e.ge ⟨hg y hy.2, fun A hA => hy.1 (w567991.2 fun z hz => (e.le hz).2 A hA)⟩))
  exact w586492 (w567991.1 (t.ge (Submodule.mem_top (x := g))) x hx)

theorem v910903 (w812138 : w585076) (w102498 : w999032) : w361501 := by
  refine fun N M => ⟨fun Y => ⟨fun b h => ⟨⟨w331058 h.1, w812138 _ b Y h.2.1⟩, h.2.2⟩, fun h => (w843639 w102498 (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun Γ => ⟨fun b h => ⟨⟨w331058 h.1, w812138 _ b Γ h.2.1⟩, h.2.2⟩, fun h => (w843639 w102498 (fun x hx => ?_) h.1).mono fun b c => ⟨c.1, c.2, h.2⟩⟩,
    fun R h => w227492 h⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact ⟨X i, (eval_X i).trans_ne hi, fun y hy => Function.ne_iff.2 ⟨i, (eval_X i).symm.trans_ne hy⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
    refine ⟨X (.inl i) * X (.inr j), ?_, fun y hy => ?_⟩
    · rw [map_mul, eval_X, eval_X]
      exact mul_ne_zero hi hj
    · rw [map_mul, eval_X, eval_X] at hy
      exact ⟨Function.ne_iff.2 ⟨i, left_ne_zero_of_mul hy⟩, Function.ne_iff.2 ⟨j, right_ne_zero_of_mul hy⟩⟩
end w419881.w577899
