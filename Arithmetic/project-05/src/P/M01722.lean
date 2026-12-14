module

public import P.M98568

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198

variable {Γ Δ Θ : Type}

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg
theorem w019106 (A : w131897 → Prop) : v780494 A ≤ 1 := measureReal_le_one
theorem w344807 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := measureReal_mono h
theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B := congrArg v780494 (funext fun ω => propext (h ω))
theorem w206529 {A : w131897 → Prop} (h : ∀ ω, ¬A ω) : v780494 A = 0 := by
  rw [v780494, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem w663582 : v780494 (fun _ => True) = 1 := by simp [v780494]
theorem w325027 {A B : w131897 → Prop} {τ : ℝ} (hB : v780494 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    v780494 (fun ω => ¬A ω) ≤ τ := (w344807 fun ω => mt (h ω)).trans hB
theorem w268309 {A B C : w131897 → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : v780494 A ≤ v780494 B + v780494 C :=
  calc v780494 A ≤ v780494 fun ω => B ω ∨ C ω := w344807 fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ v780494 B + v780494 C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem w227341 (Z Z' : w131897 → Γ) (P : Γ → Prop) :
    v780494 (fun ω => P (Z ω)) ≤ v780494 (fun ω => P (Z' ω)) + v780494 fun ω => Z ω ≠ Z' ω :=
  w268309 fun _ h h' => not_not.1 h' ▸ h
theorem w672579 (Z Z' : w131897 → Γ) (P : Γ → Prop) :
    |v780494 (fun ω => P (Z ω)) - v780494 fun ω => P (Z' ω)| ≤ v780494 fun ω => Z ω ≠ Z' ω := by
  have h := w227341 Z' Z P
  rw [w262259 (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [w227341 Z Z' P], by linarith⟩

theorem w863886 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.v908891 h').comp fun c => f c.1 c.2
theorem w307206 (c : Γ) : Loc fun _ : w131897 => c := ⟨∅, fun _ _ _ => rfl⟩
theorem w794093 {A : w131897 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem w378899 (A : w131897 → Prop) {B : w131897 → Prop} (hB : Loc B) :
    v780494 A = v780494 (fun ω => A ω ∧ B ω) + v780494 fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (w794093 hB)).symm
theorem w658072 {A : w131897 → Prop} {W : w131897 → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    v780494 A = ∑ w ∈ s, v780494 fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [v780494, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ w713276 => Set.disjoint_left.2 fun ω h h' => w713276 (h.2.symm.trans h'.2)
  · exact fun w _ => w794093 (w863886 hA hW fun a b => a ∧ b = w)
theorem w181075 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ DependsOn Z' (I : Set v642603) :=
  let ⟨I, hI⟩ := h.v908891 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem w873154 {Z : w131897 → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, w307206 _, fun _ _ => by simp [v780494]⟩
theorem w838602 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem w667195 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem w831634 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    v780494 (fun ω => P (Z ω) ∧ Z' ω = z) = v780494 (fun ω => P (Z ω)) * v780494 fun ω => Z' ω = z := by
  simpa using (w838602 h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem w841384 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    v780494 (fun ω => P (Z ω) (E ω)) = 𝔼 c, v780494 fun ω => P (Z ω) c := by
  rw [w658072 (w863886 h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w262259 (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    w831634 h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem w445639 [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) (P : Γ → Prop) :
    v780494 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [w841384 hE (w873154 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [v780494, hc]
open Classical in
theorem w950119 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    v780494 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.v328050.toFinset := fun ω => by simp
  have w313712 := w658072 (w307206 True) h.2.1 hs
  rw [w663582] at w313712
  rw [w658072 (w863886 h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), w313712, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨w644953, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [w262259 (B := fun ω => P (Z w644953) (E ω) ∧ Z ω = Z w644953) fun ω => and_congr_left fun e => by rw [e],
    w831634 h, w445639 hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact w814336 _
  · exact hm w644953

open Classical in
theorem w841115 {Z : w131897 → Δ} {V V' : w131897 → Γ} (w512847 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), v780494 (fun ω => (Z ω, V ω) ∈ A) - v780494 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : w328301, w205776 k Z = Z ∧ v780494 (fun ω => w205776 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := w181075 (w512847.v908891 hV) (w512847.v908891 hV')
  obtain ⟨g, -, hg⟩ := w872715 hI hI' h
  obtain ⟨good, w926297⟩ : ∃ good : w131897 → Prop, good = fun ω => w205776 g (v908891 Z V) ω = v908891 Z V' ω := ⟨_, rfl⟩
  have w495304 : Loc good := w926297 ▸ w863886 ((w512847.v908891 hV).w205776 g) (w512847.v908891 hV') Eq
  set w021081 : w131897 → Prop := w205776 g⁻¹ good
  have w486118 : Loc w021081 := w495304.w205776 g⁻¹
  have move : ∀ P : Δ × Γ → Prop, v780494 (fun ω => P (Z ω, V' ω) ∧ good ω) = v780494 fun ω => P (Z ω, V ω) ∧ w021081 ω := by
    intro P
    rw [← w428642 g⁻¹ (w863886 (w512847.v908891 hV') w495304 fun c b => P c ∧ b)]
    refine w262259 fun ω => and_congr_left fun e => ?_
    have e' : v908891 Z V (g.1.symm (g.1 ω)) = v908891 Z V' (g.1 ω) := by
      rw [w926297] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : w294322 (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if w021081 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := w378899 (fun ω => Z ω = z) w495304
      have h₂ := w378899 (fun ω => Z ω = z) w486118
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (w863886 (w512847.v908891 hV') w495304 fun c b => (c.1, if b then some c.2 else none))
    (w863886 (w512847.v908891 hV) w486118 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have w373821 : v780494 (fun ω => ¬w021081 ω) ≤ τ := (w428642 g⁻¹ (w495304.comp Not)).trans_le (w926297 ▸ hg)
  refine w325027 w373821 fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show w021081 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem w642039 [Fintype Γ] [Nonempty Γ] {Z : w131897 → Δ} {V : w131897 → Γ} (w512847 : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), v780494 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, v780494 fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : w131897 → Γ, w369767 E ∧ Indep E Z ∧ v780494 (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := w264918 Γ w512847
  obtain ⟨k, hk, hτ⟩ := w841115 w512847 hV hE.1 (τ := τ) fun A => by
    rw [w841384 hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨w205776 k E, hE.w205776 k, hk ▸ hi.w205776 k, hτ⟩

theorem w791069 [Fintype Γ] [Nonempty Γ] {L L' : w131897 → Δ} {V E : w131897 → Γ} (hL : Loc L) (hV : Loc V)
    (hE : w369767 E) (hi : Indep E L') : ∃ E' : w131897 → Γ, w369767 E' ∧ Indep E' L ∧
      v780494 (fun ω => E' ω ≠ V ω) ≤ v780494 (fun ω => E ω ≠ V ω) + 2 * v780494 fun ω => L ω ≠ L' ω := by
  refine w642039 hL hV fun A => ?_
  have h₁ : v780494 (fun ω => (L ω, V ω) ∈ A) ≤ v780494 (fun ω => (L' ω, V ω) ∈ A) + v780494 fun ω => L ω ≠ L' ω :=
    w268309 fun _ h h' => not_not.1 h' ▸ h
  have h₂ : v780494 (fun ω => (L' ω, V ω) ∈ A) ≤ v780494 (fun ω => (L' ω, E ω) ∈ A) + v780494 fun ω => E ω ≠ V ω :=
    w268309 fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, v780494 fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((v780494 fun ω => (L ω, c) ∈ A) + v780494 fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => w268309 fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [w841384 hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem w445814 [Fintype Γ] {Z : w131897 → Δ} {V E₀ : w131897 → Γ} (hV : Loc V) (h₀ : w369767 E₀) (hi : Indep E₀ Z)
    (I : Finset v642603) : ∃ (E : w131897 → Γ) (U : Finset v642603), Disjoint I U ∧ w369767 E ∧ Indep E Z ∧
      v780494 (fun ω => E ω ≠ V ω) ≤ v780494 (fun ω => E₀ ω ≠ V ω) ∧ w704569 E (v908891 (v908891 Z V) (w886509 U)) := by
  have hW := hi.2.1.v908891 hV
  have hc : w917932 (v908891 Z V) E₀ (v908891 Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | w713276
    · rw [w262259 (B := fun ω => E₀ ω = z ∧ v908891 Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [w206529 fun ω h => w713276 (h.1.symm.trans h.2.2),
        w206529 (A := fun ω => v908891 Z V ω = c ∧ v908891 Z V ω = e) fun ω h => w713276 (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.w855205 (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have w512847 : w205776 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have w134342 : w205776 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨w205776 g E₀, U, hU.mono_left Finset.subset_union_left, h₀.w205776 g, w512847 ▸ hi.w205776 g, ?_, hf⟩
  rw [← w428642 g (w863886 h₀.1 hV Ne)]
  exact w344807 fun ω h e => h (e.trans (congrFun w134342 ω))

end w357961.w080701.v724198
