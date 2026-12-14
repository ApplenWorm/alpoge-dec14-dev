module
public import P.M16056
public import P.M77151

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset
open w387988.w897473.w765157

def w124661 (w229605 I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (w229605 + 1)

set_option maxHeartbeats 4000000 in
open Classical w439130.w642147.Frame.v349236 w439130.w843312.w448691 in
theorem w831500 (hpf : w748709) (w618006 : w188921) (w502249 : w024890)
    (w784412 : w989307) (w155234 : w617917) (w664113 : w538585) (w541919 : w279819)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394) (k : ℕ)
    (ho : o ∉ Set.range j) (z : v294081 P.L F) (S Sc w701712 : Finset F) (Ξ w264715 w106531 : M → Finset P.L) (w357815 w457383 : Finset K)
    (c : 𝓑.v185394 → F) (h : M → P.L) (m : 𝓑.v185394 → ℕ) (e : 𝓑.v185394 → 𝓑.v185394 → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ w106531 i, u ∈ Ξ i ∧ u ∈ w264715 i)
    (w573381 : ∀ i, ∀ f ∈ w357815, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ w264715 i)
    (h0 : ∀ i, ∀ f ∈ w457383, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ w264715 i)
    (w775088 : ∀ i ∉ insert o (Set.range j), v455516 P j o a₀ a₁ i ∈ Ξ i)
    (w887369 : ∀ i, ∀ u ∈ Ξ i ∪ w264715 i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (w619250 : ∀ i a, v821038 P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, w006719 P j a b ∈ z.A)
    (w672845 : ∀ a, ∀ i ∉ Set.range j, z.val (w495069 P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (w721173 : ∀ i ∉ insert o (Set.range j), z.val (v739766 P j o a₀ a₁ i) ≠ 0)
    (w123168 : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.v185394 * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (w790653 : (N : F) ∈ S)
    (w002300 : w357815.Nonempty) (w305503 : Sc ⊆ S) (w399010 : ∀ s ∈ Sc ∪ w701712, ht s ≤ Hc) (w069535 : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ w357815, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (v821038 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (v821038 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (v821038 P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (w773502 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ w701712, w s ≤ ν) → (∀ i, ∀ u ∈ w106531 i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (w495069 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (v821038 P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (w006719 P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : v721114 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : v721114 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) w264715 E) :
    (∀ i, v721114 (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => w457383.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + w701712.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (v455516 P j o a₀ a i)) ≤ w124661 (Fintype.card M) (Fintype.card 𝓑.v185394) *
        (E + ((Sc.card + w701712.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (v739766 P j o a₀ a₁ i) / z.val (v739766 P j o a₀ a₁ i')) ≤
        w124661 (Fintype.card M) (Fintype.card 𝓑.v185394) * (E + ((Sc.card + w701712.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open w439130.w843312.w448691.w261640 w439130.w843312.w448691.w253781
    w439130.w843312.w448691.w948255 in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have w393942 : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (w008794 z hA)
  have w866566 : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (w393942 hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, v767216])
  have w002931 : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ w264715 i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨w393942 (w887369 i u hu).1, w866566 (w887369 i u hu).1⟩,
      ⟨w393942 (w887369 i u hu).2, w866566 (w887369 i u hu).2⟩⟩
  have w953574 : ∀ i, ∀ u ∈ Ξ i ∪ w264715 i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    v834441 z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have w579418 : ∀ i, ∀ u ∈ Ξ i ∪ w264715 i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [w953574 i u hu]; exact div_ne_zero (w887369 i u hu).2 (w887369 i u hu).1
  have hxv : ∀ i, ∀ u ∈ w357815, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ w264715 i := w573381
  have w805837 : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ w357815,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (v821038 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (v821038 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (v821038 P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((w002931 w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.v185394 := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, w407711⟩ := w002300
  obtain ⟨w559123, w088125, w192586, w712130, w762855, w234758, w077853, -, hEF⟩ := w541919 F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ w407711).1⟩) (fun i u hu => w579418 i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := w805837 i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, w412368, hμB, w314447, w095638, w472905, w362618, -, w374189⟩ := w541919 F P.L F M (P.pd ∘ Sum.inr) z S' w264715 E
    (fun i => ⟨_, (hxv i u₀ w407711).2⟩) (fun i u hu => w579418 i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := w805837 i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ w264715 i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (v739766 P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (w495069 P j a i)) ∪
      (Finset.univ.image fun a => z.val (v455516 P j o a₀ a i))))) ∪
      ((Sc ∪ w701712) ∪ insert (N : F) (Finset.univ.image c)) with w836095
  have w984751 : ∀ i, ∀ u ∈ Ξ i ∪ w264715 i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have w982313 : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (v739766 P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (w495069 P j a i)) ∨ ∃ a, y = z.val (v455516 P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ w701712, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have w613879 : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have w327966 : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, w018205, hTν⟩ := w770236 hpf X (Sum.elim w088125 w412368)
    (fun s => by cases s with | inl i => exact w762855 i | inr i => exact w095638 i)
  have w933533 : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact w018205 y hy h0 w hw
  have w724288 : ∀ y ∈ X, y ≠ 0 → ∑ p : w877358 T, p.v668546 * Real.log (p.w048741 y) = 0 :=
    fun y hy h0 => w683583 hpf T h0 (w933533 y hy)
  set mF : M → w877358 T → ℝ := fun i => Sum.elim (w559123 i) (fun w => w088125 i w.1)
  set w734432 : M → w877358 T → ℝ := fun i => Sum.elim (μB i) (fun w => w412368 i w.1)
  have w118301 : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact w192586 i v
    | inr w => exact w712130 i w.1
  have w172686 : ∀ i p, 0 < w734432 i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact w314447 i w.1
  set lF : M → w877358 T → ℝ := fun i p => Real.log (mF i p)
  set w635617 : M → w877358 T → ℝ := fun i p => Real.log (w734432 i p)
  set lam : M → w877358 T → ℝ := fun i p => max (lF i p) (w635617 i p)
  set w585385 : M → w877358 T → ℝ := fun i p => min (lF i p) (w635617 i p)
  set w516829 : w877358 T → ℝ := fun p => ∑ s ∈ Sc ∪ w701712, max 0 (Real.log (p.w048741 s)) with w705361
  set w807948 : w877358 T → ℝ := fun p => Real.log (max 1 (p.w048741 (N : F)) * max 1 (p.w048741 (N : F)⁻¹))
    with hrN
  have w497951 : ∀ p, 0 ≤ w516829 p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have w474601 : ∀ p, 0 ≤ w807948 p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have w976881 : ∀ p : w877358 T, ∀ s ∈ Sc ∪ w701712, p.w048741 s ≤ Real.exp (w516829 p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.w048741 s := (AbsoluteValue.pos_iff p.w048741).2 h0
      calc p.w048741 s = Real.exp (Real.log (p.w048741 s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (w516829 p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.w048741 s)))
              (fun s _ => le_max_left _ _) hs))
  have w563615 : ∀ p, 1 ≤ Real.exp (w516829 p) := fun p => Real.one_le_exp (w497951 p)
  have w533761 : ∀ i p, Real.log (min (mF i p) (w734432 i p)) = w585385 i p := fun i p =>
    w949694 (w118301 i p) (w172686 i p)
  have w437349 : ∀ i p, Real.log (max (mF i p) (w734432 i p)) = lam i p := fun i p =>
    w008310 (w118301 i p) (w172686 i p)
  have w676531 : ∀ p : w877358 T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.w048741 (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact w234758 i v u hu
    | inr w => exact w077853 i w.1 u hu (hadm w rfl)
  have w295048 : ∀ p : w877358 T, ∀ i, ∀ u ∈ w264715 i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.w048741 (z.val (P.pd (.inr i) u / u)) ≤ w734432 i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact w472905 i v u hu
    | inr w => exact w362618 i w.1 u hu (hadm w rfl)
  set w757149 : w877358 T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : w877358 T, w757149 p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have w706868 : ∀ p, w757149 p → ∀ i, ∀ u ∈ Ξ i, p.w048741 (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => w676531 p i u hu fun w hp hg => absurd hg (hb w hp)
  have w977793 : ∀ p, w757149 p → ∀ i, ∀ u ∈ w264715 i, p.w048741 (z.val (P.pd (.inr i) u / u)) ≤ w734432 i p :=
    fun p hb i u hu => w295048 p i u hu fun w hp hg => absurd hg (hb w hp)
  have w926297 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (v821038 P (.inr i) a)) ≤ min (mF i (.inr w)) (w734432 i (.inr w))) ∧
      ∀ a b, w.1 (z.val (v821038 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (v821038 P (.inr i) b)) ≤
          min (mF i (.inr w)) (w734432 i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := w805837 i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [w953574 i _ (Finset.mem_union_left _ hxu.1), w559644, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : w877358 T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      w676531 (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ w734432 i (.inr w) :=
      w295048 (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have w963547 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((w002931 w.1).1 hw s (w305503 hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (w002931 w.1).1 hw _ w790653
  have w631487 : ∀ w : T, IsNonarchimedean (w877358.w048741 (Sum.inr w : w877358 T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have w225198 : ∀ p : w877358 T, IsNonarchimedean p.w048741 ∨ ∀ n : ℕ, (n : ℝ) ≤ p.w048741 n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [w900104]
    | inr w => exact Or.inl (w631487 w)
  set η : ℝ := 1 / (k + 1) with hη
  have w458178 : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have w367924 : ∀ i p, Real.log (p.w048741 (z.val (h i))) ≤ r * w585385 i p + η * r * w516829 p + w807948 p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (w734432 i p) := fun i => lt_min (w118301 i p) (w172686 i p)
    have hpos : 0 < p.w048741 (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have w700477 := ((w773502 p.w048741 _ (w225198 p) hμ).1 (Real.exp (w516829 p)) (w563615 p)
        (fun s hs => w976881 p s (Finset.mem_union_left _ hs)) (fun s hs => w976881 p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (w706868 p hb i u (hc i u hu).1) (w977793 p hb i u (hc i u hu).2))).1 i
      beta_reduce at w700477
      have hLp : 0 < max 1 (p.w048741 (N : F)) * max 1 (p.w048741 (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos w700477
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        w533761] at hl
      have w523639 : w807948 p = Real.log (max 1 (p.w048741 (N : F)) * max 1 (p.w048741 (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * w516829 p = η * r * w516829 p := by rw [hη]; ring
      linarith
    · have hgd := ((w773502 _ _ (w225198 _) hμ).2 (w631487 w) (w963547 w hw) (hN1 w hw)
        (fun i a => (w926297 w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, w533761] at hl
      have h1 : 0 ≤ η * r * w516829 (.inr w) := by have := w497951 (.inr w); positivity
      have := w474601 (.inr w)
      linarith
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN
  have w061437 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w554427 : ∀ v : InfinitePlace F, w807948 (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, w900104, max_eq_right w061437, max_eq_left (inv_le_one_of_one_le₀ w061437), mul_one]
  have w519218 : ∀ w : T, w807948 (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (w739262 w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra w738511
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact w738511 (w933533 _ w613879 w h)
    have w990699 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 w990699) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have w602055 : ∑ p : w877358 T, p.v668546 * w807948 p = 2 * Real.log N := by
    have h1 : ∑ p : w877358 T, p.v668546 * w807948 p = ∑ p : w877358 T, p.v668546 *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [w554427 v]; rfl
        | inr w => rw [w519218 w]; rfl
    have h2 := w400130 T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(w618006 F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : w877358 T, p.v668546 * w516829 p with hV
  set ρ : ℝ := 2 * Real.log N with w782590
  have w401770 : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : w877358 T, 0 ≤ p.v668546 := fun p => p.v508280
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (w497951 p)
  have w525143 : V ≤ (Sc.card + w701712.card) * Hc := by
    have w833412 : V = ∑ s ∈ Sc ∪ w701712, ht s := by
      rw [hV]
      simp only [w705361, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [w163764 T s (w933533 s (hXs s hs))]
    rw [w833412]
    calc ∑ s ∈ Sc ∪ w701712, ht s ≤ ∑ _s ∈ Sc ∪ w701712, Hc := Finset.sum_le_sum fun s hs => w399010 s hs
      _ = (Sc ∪ w701712).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + w701712.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc w701712
  set lo : ℝ := η * V + ρ / r with hlo
  have w971163 : 0 ≤ lo := by positivity
  have w159613 : ∀ i, -lo ≤ ∑ p : w877358 T, p.v668546 * min (lF i p) (w635617 i p) := fun i => by
    have w767044 : z.val (h i) ∈ X := w982313 i _ (Or.inl rfl)
    have := w155234 (w877358 T) w877358.v668546 (fun p => Real.log (p.w048741 (z.val (h i)))) (w585385 i) w516829 w807948 r η hr'
      hwt (w724288 _ w767044 (hh i)) (w367924 i)
    rw [w602055] at this
    rw [hlo]
    linarith
  have w326642 : ∀ i, ∑ p : w877358 T, p.v668546 * lF i p =
      (∑ v, v.mult * Real.log (w559123 i v) + ∑ᶠ w, Real.log (w088125 i w)) / finrank ℚ F := fun i => by
    rw [← w400130 T (fun v => Real.log (w559123 i v)) (fun w => Real.log (w088125 i w))
      (fun w hw => hTν (.inl i) w (fun h1 : w088125 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have w850908 : ∀ i, ∑ p : w877358 T, p.v668546 * w635617 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (w412368 i w)) / finrank ℚ F := fun i => by
    rw [← w400130 T (fun v => Real.log (μB i v)) (fun w => Real.log (w412368 i w))
      (fun w hw => hTν (.inr i) w (fun h1 : w412368 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : w877358 T, p.v668546 * lF i p ≤ E := by simp only [w326642]; exact hEF
  have w550553 : ∑ i, ∑ p : w877358 T, p.v668546 * w635617 i p ≤ E := by simp only [w850908]; exact w374189
  have w591021 := fun i => w373176 w877358.v668546 hwt lF w635617 w971163 hFE w550553 w159613 i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have w416294 : 0 ≤ U := by positivity
  have w870961 : ∀ i, ∑ p : w877358 T, p.v668546 * lam i p ≤ U := fun i => (w591021 i).2
  have : Nonempty 𝓑.v185394 := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (w123168 a).1
  have w154131 : ∀ a, ∀ i ∉ Set.range j, w495069 P j a i ∈ z.A ∧ (w495069 P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨w393942 (w672845 a i hi), w866566 (w672845 a i hi)⟩
  have w004919 : ∀ i, ∀ u ∈ Ξ i ∪ w264715 i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have w934788 : ∀ i p, Real.exp (lam i p) = max (mF i p) (w734432 i p) := fun i p => by
    rw [← w437349, Real.exp_log (lt_max_of_lt_left (w118301 i p))]
  have w403887 : ∀ a i, z.val (w495069 P j a i) =
      ∑ b, z.val (w006719 P j a b) * z.val (v821038 P (.inr i) b) := fun a i => by
    unfold w495069
    rw [v082918 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (w619250 i b).1)]
    exact Finset.sum_congr rfl fun b _ => v939105 z (hdc a b) (w619250 i b).1
  have w789557 : ∀ p, w757149 p → ∀ i l, l ≠ i →
      p.w048741 (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (w734432 i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [w953574 i _ hm, w453363 P hl, v511997, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (w706868 p hb i _ hm').trans (le_max_left _ _)
    · exact (w977793 p hb i _ hm').trans (le_max_right _ _)
  have w011886 : ∀ a (p : w877358 T), Real.log (∏ b, max (mF (j b) p) (w734432 (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (w118301 (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, w437349]
  have w691849 : ∀ a (p : w877358 T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      w807948 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * w516829 p := fun a p => by
    have := w474601 p
    have : 0 ≤ η * m a * w516829 p := by have := w497951 p; positivity
    linarith
  have w931733 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : w877358 T),
      Real.log (p.w048741 (c a)) +
          m a * (Real.log (p.w048741 (z.val (w495069 P j a i.1))) - lam i.1 p) ≤
        w807948 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * w516829 p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (w734432 i p) := fun i => lt_max_of_lt_left (w118301 i p)
    have w961853 : c a * z.val (w495069 P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (w672845 a i.1 i.2))
    have w463900 : Real.log (p.w048741 (c a * z.val (w495069 P j a i.1) ^ m a)) =
        Real.log (p.w048741 (c a)) + m a * Real.log (p.w048741 (z.val (w495069 P j a i.1))) := by
      rw [w187949 _ (hc0 a) (pow_ne_zero _ (w672845 a i.1 i.2)), w368890]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have w700477 := ((w773502 p.w048741 _ (w225198 p) hμ).1 (Real.exp (w516829 p)) (w563615 p)
        (fun s hs => w976881 p s (Finset.mem_union_left _ hs)) (fun s hs => w976881 p s (Finset.mem_union_right _ hs))
        (fun i u hu => (w706868 p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (w789557 p hb) a i.1
      beta_reduce at w700477
      have hLp : 0 < max 1 (p.w048741 (N : F)) * max 1 (p.w048741 (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (w734432 (j b) p) ^ e a b) * max (mF i.1 p) (w734432 i.1 p) ^ m a *
          Real.exp (w516829 p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 w961853) w700477
      rw [Real.log_mul hLp.ne' hB.ne', w902725 (fun b => max (mF (j b) p) (w734432 (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, w463900, w437349] at hl
      simp only [w437349] at hl
      have w523639 : w807948 p = Real.log (max 1 (p.w048741 (N : F)) * max 1 (p.w048741 (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * w516829 p = η * m a * w516829 p := by rw [hη]; ring
      linarith
    · have hgd := ((w773502 _ _ (w225198 _) hμ).2 (w631487 w) (w963547 w hw) (hN1 w hw)
        (fun i a => ((w926297 w hw i).1 a).trans min_le_max)).2 a
      have hdl := w157904 (w877358.w048741 (Sum.inr w : w877358 T)) (w631487 w) (c a)
        (fun b => z.val (w006719 P j a b)) (fun b => z.val (v821038 P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (w734432 i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((w926297 w hw i.1).1 b).trans min_le_max)
      rw [← w403887] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 w961853) hdl
      rw [w463900, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), w011886, Real.log_pow, w437349] at hl
      have := w691849 a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.v185394 → {i : M // i ∉ Set.range j} → w877358 T → ℝ :=
    fun a i p => Real.log (p.w048741 (z.val (w495069 P j a i.1)))
  set w809109 : 𝓑.v185394 → w877358 T → ℝ := fun a p => Real.log (p.w048741 (c a))
  set w342743 : {i : M // i ∉ Set.range j} → w877358 T → ℝ := fun i => lam i.1
  set R : 𝓑.v185394 → w877358 T → ℝ := fun a p => w807948 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * w516829 p
  set w566685 : 𝓑.v185394 → ℝ := fun a => (m a : ℝ) with w944736
  have w509585 : ∀ a i, v455516 P j o a₀ a i = w495069 P j a i * (w495069 P j a o)⁻¹ *
      (w495069 P j a₀ i)⁻¹ * w495069 P j a₀ o := fun a i => by
    simp only [v455516, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have w085552 : ∀ a, ∀ i ∉ Set.range j,
      z.val (w495069 P j a i * (w495069 P j a o)⁻¹ * (w495069 P j a₀ i)⁻¹ * w495069 P j a₀ o) =
      z.val (w495069 P j a i) * (z.val (w495069 P j a o))⁻¹ * (z.val (w495069 P j a₀ i))⁻¹ *
        z.val (w495069 P j a₀ o) := fun a i hi => by
    have h1 := (w154131 a i hi).1
    have h2 := (w154131 a o ho).1
    have h2' := (w154131 a o ho).2
    have h3 := (w154131 a₀ i hi).1
    have w977972 := (w154131 a₀ i hi).2
    have h4 := (w154131 a₀ o ho).1
    rw [v939105 z (z.A.mul_mem (z.A.mul_mem h1 h2') w977972) h4, v939105 z (z.A.mul_mem h1 h2') w977972,
      v939105 z h1 h2', v122144 z h2 h2', v122144 z h3 w977972]
  have w418901 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : w877358 T),
      Real.log (p.w048741 (z.val (v455516 P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [w509585, w085552 a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact w511992 ((AbsoluteValue.pos_iff _).2 (w672845 a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (w672845 a o ho)) ((AbsoluteValue.pos_iff _).2 (w672845 a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (w672845 a₀ o ho))
  have w421781 : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : w877358 T,
      Real.log (p.w048741 (z.val (v739766 P j o a₀ a₁ i.1))) ≤
          w342743 i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.w048741 (z.val (v739766 P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - w809109 a₀ p) / w566685 a₀ + (R a₁ p - w809109 a₁ p) / w566685 a₁ + 3 * w342743 i p - 3 * L a₀ i p := by
    intro i w152338 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim w152338 i.2
    have hs0 : z.val (v739766 P j o a₀ a₁ i.1) ≠ 0 := w721173 i.1 hi'
    have w645714 := w672845 a₁ i.1 i.2
    have w170498 := w672845 a₁ o ho
    have w806280 := w672845 a₀ i.1 i.2
    have w435065 := w672845 a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have w006385 : v455516 P j o a₀ a₁ i.1 ∈ Ξ i.1 := w775088 i.1 hi'
      have hrm : v455516 P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ w264715 i.1 := Finset.mem_union_left _ w006385
      have hr0 : v455516 P j o a₀ a₁ i.1 ≠ 0 := hnez (w887369 i.1 _ hrm).1
      have w107972 := w707774 P j o a₀ a₁ i.1 z hr0 (w004919 i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (w154131 a₀ i.1 i.2).1 (w154131 a₀ i.1 i.2).2 (by rw [w509585, w085552 a₁ i.1 i.2])
      have hq : p.w048741 (z.val (P.pd (.inr i.1) (v455516 P j o a₀ a₁ i.1) / v455516 P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [w934788]
        exact (w706868 p hb i.1 _ w006385).trans (le_max_left _ _)
      exact w374118 p.w048741 w107972 hs0 w645714 w170498 w806280 w435065 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (w734432 i (.inr w)) := fun i => lt_max_of_lt_left (w118301 i _)
      have hgd := ((w773502 _ _ (w225198 _) hμ).2 (w631487 w) (w963547 w hw) (hN1 w hw)
        (fun i a => ((w926297 w hw i).1 a).trans min_le_max)).2
      have w107972 := w943456 P j a₀ a₁ z i.2 (Ne.symm w152338) (w154131 a₀ i.1 i.2).1
        (w154131 a₀ i.1 i.2).2 (w154131 a₁ i.1 i.2).1 (w154131 a₀ o ho).1 (w154131 a₁ o ho).1 (w154131 a₁ o ho).2 hdc
        (w619250 i.1) (hnez w806280) (hnez w435065) (hnez w170498)
      have hα : ∀ a', ∀ b, w877358.w048741 (Sum.inr w : w877358 T) (z.val (w006719 P j a' b)) ≤
          Real.exp ((R a' (.inr w) - w809109 a' (.inr w)) / w566685 a') := fun a' b =>
        w361826 _ (w123168 a').1 (w123168 a').2.1 (hgd a' b) (by rw [w011886]; exact w691849 a' (.inr w))
      exact w250141 (w877358.w048741 (Sum.inr w : w877358 T)) w664113 (w631487 w)
        (fun b => z.val (v821038 P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (w006719 P j a₀ b))
        (fun b => z.val (w006719 P j a₁ b)) (lam := lam i.1 (.inr w)) w107972 hs0 w435065 w170498 w806280
        (fun a b => ((w926297 w hw i.1).2 a b).trans (by
          rw [w934788]; exact pow_le_pow_left₀ (lt_min (w118301 _ _) (w172686 _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have w863149 : ∀ a, ∑ p : w877358 T, p.v668546 * w809109 a p = 0 := fun a => w724288 _ (w327966 a) (w123168 a).1
  have w109900 : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : w877358 T, p.v668546 * L a i p = 0 := fun a i =>
    w724288 _ (w982313 i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (w672845 a i.1 i.2)
  have w155656 : ∀ a, 0 < w566685 a := fun a => by simp only [w944736]; exact_mod_cast (w123168 a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.v185394 * 2 ^ Fintype.card 𝓑.v185394 with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with w880091
  have hQ : ∀ a, (∑ p : w877358 T, p.v668546 * R a p) / w566685 a ≤ Q := fun a => by
    have := w389699 w877358.v668546 w807948 w516829 (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      w602055 w401770 (by exact_mod_cast (w123168 a).2.1) w458178 (fun b => ⟨by positivity, by exact_mod_cast (w123168 a).2.2 b⟩)
      w416294 (fun b => w870961 (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [w880091, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : w877358 T, p.v668546 * w342743 i p ≤ U := fun i => w870961 i.1
  set w763331 : ℝ := (Sc.card + w701712.card) * Hc / (k + 1) + 2 * Real.log N with w262360
  have w442535 : η * V ≤ (Sc.card + w701712.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right w525143 (by positivity)
  have w160814 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self w401770 (by exact_mod_cast hr)
  have w213798 : lo ≤ w763331 := by rw [hlo, w262360]; linarith
  have w586594 : ρ ≤ w763331 := by
    rw [w262360]; have : 0 ≤ (Sc.card + w701712.card) * Hc / (k + 1) := by positivity
    linarith
  have w308374 : η * V ≤ w763331 := by rw [w262360]; linarith
  have w897700 : 0 ≤ η * V := mul_nonneg w458178 hV0
  have w446516 := w514369 (w229605 := Fintype.card M) (g₂ := g₂) (E := E) (w763331 := w763331) (lo := lo) (ρ := ρ)
    (w583387 := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE w971163 w213798 w401770 w586594 w897700 w308374 rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = w124661 (Fintype.card M) (Fintype.card 𝓑.v185394) := by
    rw [hg₂, w124661]
  rw [hκ] at w446516
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have w157570 : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, w010029⟩ := Finset.mem_map.1 (hb' () w)
      rw [← w010029]
      exact h0 i u hu
    have w928134 : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, w010029⟩ := Finset.mem_map.1 (ha' () v)
      rw [← w010029]
      exact h0 i u hu
    have key : w556843 (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : w877358 T, p.v668546 * lF i p := by
      unfold w556843
      rw [← w400130 T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => w933533 _ (w984751 i _ (Finset.mem_union_left _ (w157570 w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (w579418 i _ (Finset.mem_union_left _ (w928134 v))))
          (w234758 i v _ (w928134 v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (w579418 i _ (Finset.mem_union_left _ (w157570 w.1))))
          (w077853 i w.1 _ (w157570 w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (w591021 i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left w213798 (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have w894497 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [w163764 T _ (w933533 _ (w982313 i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := w611502 w877358.v668546 w502249 hwt L w342743 w809109 R w566685 Q U w155656 w863149 w109900 w931733 hQ hUI a a₀ ⟨i, w894497⟩ o'
    have heq : ∑ p : w877358 T, p.v668546 * max 0 (Real.log (p.w048741 (z.val (v455516 P j o a₀ a i)))) =
        ∑ p : w877358 T, p.v668546 * max 0 (L a ⟨i, w894497⟩ p - L a o' p - L a₀ ⟨i, w894497⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [w418901 a ⟨i, w894497⟩ p]
    linarith [w446516.1]
  ·
    have w894497 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have w993422 : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have w152338 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have w242508 : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := w721173 i hi
    have w936455 := w721173 i' hi'
    have w491714 : z.val (v739766 P j o a₀ a₁ i) ∈ X := w982313 i _ (Or.inr (Or.inl rfl))
    have w000656 : z.val (v739766 P j o a₀ a₁ i') ∈ X := w982313 i' _ (Or.inr (Or.inl rfl))
    rw [w163764 T _ (fun w hw => ?_)]
    · have w836344 := w161788 w877358.v668546 w784412 hwt L w342743 w809109 R w566685 Q U a₀ a₁ o' ⟨i, w894497⟩ ⟨i', w993422⟩
        (fun p => Real.log (p.w048741 (z.val (v739766 P j o a₀ a₁ i))))
        (fun p => Real.log (p.w048741 (z.val (v739766 P j o a₀ a₁ i')))) w155656 w863149 w109900 w931733 hQ hUI
        (w724288 _ w491714 hs0) (w724288 _ w000656 w936455) (w421781 ⟨i, w894497⟩ w152338) (w421781 ⟨i', w993422⟩ w242508)
      have heq : ∑ p : w877358 T, p.v668546 * max 0 (Real.log (p.w048741
            (z.val (v739766 P j o a₀ a₁ i) / z.val (v739766 P j o a₀ a₁ i')))) =
          ∑ p : w877358 T, p.v668546 * max 0 (Real.log (p.w048741 (z.val (v739766 P j o a₀ a₁ i))) -
            Real.log (p.w048741 (z.val (v739766 P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 w936455).ne']
      linarith [w446516.2]
    · have hw1 : w (z.val (v739766 P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have w503105 : w (z.val (v739766 P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 w936455).ne'
      rw [map_div₀, Real.log_div hw1 w503105] at hw
      by_cases h1 : Real.log (w (z.val (v739766 P j o a₀ a₁ i))) = 0
      · exact w933533 _ w000656 w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact w933533 _ w491714 w h1

end w387988.w897473
