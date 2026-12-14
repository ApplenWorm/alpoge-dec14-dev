module

public import P.M98568

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198
open w063112

variable {Γ Δ Θ : Type}

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := w063112.w814336 A
theorem w019106 (A : w131897 → Prop) : v780494 A ≤ 1 := w063112.w019106 A
theorem w344807 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B :=
  measureReal_mono fun ω => h ω
theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B := w063112.w262259 h
theorem w206529 {A : w131897 → Prop} (h : ∀ ω, ¬A ω) : v780494 A = 0 := w030168 h
theorem w663582 : v780494 (fun _ => True) = 1 := w147101 fun _ => trivial
theorem w325027 {A B : w131897 → Prop} {τ : ℝ} (hB : v780494 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    v780494 (fun ω => ¬A ω) ≤ τ :=
  (w344807 fun ω hA hB => hA (h ω hB)).trans hB
theorem w268309 {A B C : w131897 → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : v780494 A ≤ v780494 B + v780494 C :=
  (w344807 (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem w227341 (Z Z' : w131897 → Γ) (P : Γ → Prop) :
    v780494 (fun ω => P (Z ω)) ≤ v780494 (fun ω => P (Z' ω)) + v780494 fun ω => Z ω ≠ Z' ω :=
  w268309 fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem w672579 (Z Z' : w131897 → Γ) (P : Γ → Prop) :
    |v780494 (fun ω => P (Z ω)) - v780494 fun ω => P (Z' ω)| ≤ v780494 fun ω => Z ω ≠ Z' ω := by
  have h₁ := w227341 Z Z' P
  have h₂ := w227341 Z' Z P
  rw [w262259 (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem w863886 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.v908891 h').comp fun c => f c.1 c.2
theorem w307206 (c : Γ) : Loc fun _ : w131897 => c := ⟨∅, fun _ _ _ => rfl⟩
theorem w794093 {A : w131897 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  w063112.w794093 h
theorem w378899 (A : w131897 → Prop) {B : w131897 → Prop} (hB : Loc B) :
    v780494 A = v780494 (fun ω => A ω ∧ B ω) + v780494 fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (w794093 hB)).symm
theorem w658072 {A : w131897 → Prop} {W : w131897 → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : v780494 A = ∑ w ∈ s, v780494 fun ω => A ω ∧ W ω = w :=
  (w266787 hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => w262259 fun _ => and_comm)
theorem w181075 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ DependsOn Z' (I : Set v642603) :=
  w334028 h h'

theorem w873154 {Z : w131897 → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, w307206 (), fun c z => ?_⟩
  rw [w147101 (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact w262259 fun _ => and_iff_left (Subsingleton.elim _ _)
theorem w838602 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z) :
    Indep Y Z' := h.mono hY (w656511 Z')
theorem w667195 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z') :
    Indep Z Y := h.mono (w656511 Z) hY
theorem w831634 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    v780494 (fun ω => P (Z ω) ∧ Z' ω = z) = v780494 (fun ω => P (Z ω)) * v780494 fun ω => Z' ω = z :=
  w880111 h P (· = z)
theorem w841384 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : v780494 (fun ω => P (Z ω) (E ω)) = 𝔼 c, v780494 fun ω => P (Z ω) c := by
  rw [w658072 (w863886 h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w262259 (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], w831634 h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem w445639 [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) (P : Γ → Prop) :
    v780494 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [w841384 hE (w873154 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [w147101 fun _ => hc, w030168 fun _ => hc]
open Classical in
theorem w950119 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    v780494 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := w620169 h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [w841384 hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (w744597 h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * v780494 fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, w710407 h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (w814336 _)

open Classical in
private theorem w658137 {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      w932335.v780494 (fun x => f x ≠ f' (e x)) =
        w932335.v780494 (fun x => (k x, f' x) ∈ A) - w932335.v780494 fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have w821279 : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← w836704 e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold w932335.v780494
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint w821279).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem w841115 {Z : w131897 → Δ} {V V' : w131897 → Γ} (w512847 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), v780494 (fun ω => (Z ω, V ω) ∈ A) - v780494 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : w328301, w205776 k Z = Z ∧ v780494 (fun ω => w205776 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := w512847.v908891 (hV.v908891 hV')
  have w517678 : DependsOn Z (I : Set v642603) := fun _ _ e => congrArg Prod.fst (hI e)
  have w285140 : DependsOn V (I : Set v642603) := fun _ _ e => congrArg (·.2.1) (hI e)
  have w818682 : DependsOn V' (I : Set v642603) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := w658137 (fun x => Z (v973109 I x)) (fun x => V' (v973109 I x))
    fun x => V (v973109 I x)
  obtain ⟨g, hg, act⟩ := w707871 I e
  let k : w328301 := ⟨g, I, hg⟩
  have tg : ∀ ω, w886509 I (g ω) = e (w886509 I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← w977548 w517678 (g ω), tg, ke, w977548 w517678]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set v642603) := fun ω ω' eq => by
    have : w886509 I ω = w886509 I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [w818682 eq, ← w977548 w285140 (g ω), ← w977548 w285140 (g ω'), tg, tg, this]
  have dA : ∀ W : w131897 → Γ, DependsOn W (I : Set v642603) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set v642603) :=
    fun W w371869 _ _ e => congrArg (· ∈ A) (Prod.ext (w517678 e) (w371869 e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => w205776 k V' ω ≠ V ω) = w205776 k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, w428642 k ⟨I, dep⟩, w432888 dep, w432888 (dA V w285140), w432888 (dA V' w818682), w631387,
    w631387, w631387, ← he]
  exact congrArg w932335.v780494 (funext fun x => by rw [← w977548 w285140 (g _), tg, w465715])
theorem w642039 [Fintype Γ] [Nonempty Γ] {Z : w131897 → Δ} {V : w131897 → Γ} (w512847 : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      v780494 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, v780494 fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : w131897 → Γ, w369767 E ∧ Indep E Z ∧ v780494 (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := w264918 Γ w512847
  obtain ⟨k, hk, hτ⟩ := w841115 w512847 hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [w841384 u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨w205776 k E₀, u₀.w205776 k, hk ▸ i₀.w205776 k, hτ⟩
theorem w791069 [Fintype Γ] [Nonempty Γ] {L L' : w131897 → Δ} {V E : w131897 → Γ} (hL : Loc L)
    (hV : Loc V) (hE : w369767 E) (hi : Indep E L') : ∃ E' : w131897 → Γ, w369767 E' ∧ Indep E' L ∧
      v780494 (fun ω => E' ω ≠ V ω) ≤ v780494 (fun ω => E ω ≠ V ω) + 2 * v780494 fun ω => L ω ≠ L' ω := by
  refine w642039 hL hV fun A => ?_
  have h₁ := w227341 (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := w268309 (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : v780494 (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, v780494 fun ω => (L ω, c) ∈ A) + v780494 fun ω => L ω ≠ L' ω := by
    rw [w841384 hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (v780494 fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (w227341 L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [w262259 (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem w445814 [Fintype Γ] {Z : w131897 → Δ} {V E₀ : w131897 → Γ} (hV : Loc V) (h₀ : w369767 E₀)
    (hi : Indep E₀ Z) (I : Finset v642603) :
    ∃ (E : w131897 → Γ) (U : Finset v642603), Disjoint I U ∧ w369767 E ∧ Indep E Z ∧
      v780494 (fun ω => E ω ≠ V ω) ≤ v780494 (fun ω => E₀ ω ≠ V ω) ∧ w704569 E (v908891 (v908891 Z V) (w886509 U)) := by
  have hP : Loc (v908891 Z V) := hi.2.1.v908891 hV
  obtain ⟨K, hK⟩ := id hP
  have cond : w917932 (v908891 Z V) E₀ (v908891 Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact w262259 fun _ => by tauto
    · rw [w206529 (A := fun ω => v908891 Z V ω = c ∧ E₀ ω = z ∧ v908891 Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        w206529 (A := fun ω => v908891 Z V ω = c ∧ v908891 Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.w855205 (w656511 _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have w455624 : w205776 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : w205776 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨w205776 g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.w205776 g,
    w455624 ▸ hi.w205776 g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact w428642 g (w863886 h₀.1 hV (· ≠ ·))

end w357961.w080701.v724198
