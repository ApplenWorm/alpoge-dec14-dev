import P.M70473

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem w985024 (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem v986156 (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem v022012 {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem w325991 (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (w985024 u s))

variable [Field M]

theorem w744162 (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (v510590 a s v) = size (fun i => v (a i)) s := Real.exp_log (w325991 _ _)

theorem w259036 (a : ι → M) (s : Finset ι) : 0 ≤ v510590 a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast w985024 _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem w072862.v815630 {v : Valuation M ℝ≥0} (h : w072862 F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem w950745.mono (h : φ ≤ ψ) : w950745 F φ ⊆ w950745 F ψ := fun _ hf v w573381 => (hf v w573381).trans (Real.exp_le_exp.2 (h v))

theorem w950745.mul (hf : f ∈ w950745 F φ) (hg : g ∈ w950745 F ψ) : f * g ∈ w950745 F (φ + ψ) := fun v w573381 => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v w573381) (hg v w573381) (by positivity) (by positivity)

theorem w950745.const (c : F) : algebraMap F M c ∈ w950745 F (0 : Valuation M ℝ≥0 → ℝ) := fun v w573381 => by
  simpa using w573381.v815630 c

theorem w950745.v122109 : (1 : M) ∈ w950745 F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using w950745.const (M := M) (1 : F)

theorem w950745.pow (hf : f ∈ w950745 F φ) (n : ℕ) : f ^ n ∈ w950745 F (n • φ) := by
  induction n with
  | zero => simpa using w950745.v122109
  | succ n ih => rw [pow_succ, succ_nsmul]; exact w950745.mul ih hf

theorem w950745.v227210 {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ w950745 F (φ i)) :
    ∏ i ∈ s, f i ∈ w950745 F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w950745.v122109
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w950745.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem w950745.v510590 {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ w950745 F (v510590 a s) := fun v _ => by
  rw [w744162]; exact_mod_cast v986156 (fun i => v (a i)) h

variable (F φ) in
def w367658 : Submodule F M where
  carrier := w950745 F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v w573381 := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v w573381) (hb v w573381)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using w950745.mul (w950745.const c) ha

theorem w950745.v814383 {S : Set M} (h : S ⊆ w950745 F φ) (hf : f ∈ Submodule.span F S) : f ∈ w950745 F φ :=
  Submodule.span_le (p := w367658 F φ) |>.2 h hf

theorem w950745.w509514 {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ w950745 F (φ - v610620.v510590 a s) ↔ f ∈ w950745 F φ ∧ ∀ i ∈ s, f * a i ∈ w950745 F φ := by
  refine ⟨fun h => ⟨w950745.mono (sub_le_self _ (w259036 a s)) h, fun i hi => ?_⟩, fun h v w573381 => ?_⟩
  · simpa using w950745.mul h (w950745.v510590 a hi)
  · rw [Pi.sub_apply, Real.exp_sub, w744162, le_div_iff₀ (w325991 _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v w573381, fun i hi => by rw [← map_mul]; exact h.2 i hi v w573381⟩
    exact_mod_cast this

theorem w618655.v221160 (h : 0 ≤ φ) : φ ∈ w618655 F := ⟨1, one_ne_zero, w950745.mono h w950745.v122109⟩

theorem w618655.add (h : φ ∈ w618655 F) (h' : ψ ∈ w618655 F) : φ + ψ ∈ w618655 F :=
  let ⟨f, w085608, hf⟩ := h
  let ⟨g, w586492, hg⟩ := h'
  ⟨f * g, mul_ne_zero w085608 w586492, w950745.mul hf hg⟩

theorem w618655.v246168 (h : φ ∈ w618655 F) (n : ℕ) : n • φ ∈ w618655 F :=
  let ⟨f, w085608, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n w085608, w950745.pow hf n⟩

theorem w898903.mono {A B : Finset M} (h : w898903 F A) (hAB : A ⊆ B) : w898903 F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem v753664.v665726 : v753664 F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem v753664.mono (h : v753664 F S d) (hS : S ⊆ T) : v753664 F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem v753664.v868780 {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : v753664 F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem w964388.mono (h : w964388 F T d) (hS : S ⊆ T) (hd : d ≤ e) : w964388 F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem w964388.w345183 (h : w964388 F S d) : ∃ e, v753664 F S e ∧ w964388 F S e := by
  classical
  exact ⟨Nat.findGreatest (v753664 F S) d, Nat.findGreatest_spec d.zero_le v753664.v665726,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem w964388.w079297 (h : w964388 F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.w345183
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C w351783 : Set G} {A : G}

theorem v144735.v891801 (h : v144735 C w351783) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.w947723 _ ih _ hA

theorem v144735.w215139 (h : v144735 C w351783) (hA : A ∈ w351783) (n : ℕ) : n • A ∈ w351783 := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.w046127 _ ih _ hA

end

end w439130.w034418.v610620
