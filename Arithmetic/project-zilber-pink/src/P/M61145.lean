module

public import P.M11855

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w934409 w393041 w366782 w963161 w020749 w036228)
export _root_.w357961.w080701.w063112 (w420725 w664926 w083852 w812984 w692800 w949131)
export _root_.w357961.w080701.w063112 (w514767)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (w205776)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701.Loc
export _root_.w357961.w080701.Loc (v908891)
end w357961.w534253.w357961.w080701.Loc
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (w205776)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w199037 w045009 w824000 w606606 w418397 w834876)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w159237
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

private theorem w580187 (x : ZMod (p ^ (j + 1))) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem w312203 (c : ZMod (p ^ (j + 1))) (a : w617383 p j) :
    w135277 (c • a) = w117678 p 0 c • w135277 a :=
  Finsupp.ext fun _ => w197875 _ _

theorem w176721 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b :=
  Finsupp.ext fun _ => w142077 _ _

theorem w740991 (s : ZMod p) (a : w617383 p j) :
    w135277 ((s.val : ZMod (p ^ (j + 1))) • a) = s • w135277 a := by
  rw [w312203, w580187, map_natCast, ZMod.natCast_zmod_val]

theorem w688438 (i : ℕ) : w135277 (v663444 i : w617383 p j) = Finsupp.single i 1 := by
  ext m; simp [w135277, v663444, Finsupp.single_apply, w580187]

private theorem w821757 (g : w234091 p j) (l : ℕ) :
    ((w045009 (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = w135277 (v099498 g l) := by
  rw [← w688438]; exact (w045009 (p := p) (n := j)).choose_spec.2.1 g _

private theorem w631508 (g : w234091 p j) (l : ℕ) : w135277 (v099498 g l) ≠ 0 := by
  rw [← w821757]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((w045009 (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem w618105 (g : w234091 p j) : LinearIndependent (ZMod p) ![w135277 (v099498 g 0), w135277 (v099498 g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((w045009 (p := p) (n := j)).choose g).1.toLinearMap
    ((w045009 (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (w821757 g _).symm

def v427928 : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem w812321 (s : OnePoint (ZMod p)) : s ≠ v427928 s := by
  induction s using OnePoint.rec <;> simp [v427928]

theorem w309234 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![w990774 p d d' s, w990774 p d d' (v427928 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [w990774, v427928] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem w018845 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    w990774 p d d' s ≠ 0 :=
  (w309234 h s).ne_zero 0

structure w390194 (g g' : w234091 p j) (s : OnePoint (ZMod p)) : Prop where
  line : w864189 (v099498 g' 0) = w339665 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s
  w212481 : w864189 (v099498 g' 1) = w734374 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s
  w863929 : w135277 (v099498 g' 0) = w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) s
  w838710 : w135277 (v099498 g' 1) = w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) (v427928 s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' ({0, 1} : Finset ℕ))

theorem w220750 (g : w234091 p j) (s : OnePoint (ZMod p)) : ∃ g', w390194 g g' s := by
  have h := w618105 g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := w911203 ![v099498 g 1, v099498 g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : v099498 g' 0 = v099498 g 1 := hg 0
    have e₁ : v099498 g' 1 = v099498 g 0 := hg 1
    refine ⟨g', congrArg w864189 e₀, congrArg w864189 e₁, congrArg w135277 e₀, by simp [e₁, w990774, v427928], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have w199037 : w135277 (v099498 g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • v099498 g 1) =
        w135277 (v099498 g 0) + s • w135277 (v099498 g 1) := by
      rw [w486378, w740991]
    obtain ⟨g', hg⟩ := w911203 ![v099498 g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • v099498 g 1, v099498 g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact w199037
        · rfl)
      Fin.valEmbedding
    have e₀ : v099498 g' 0 = v099498 g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • v099498 g 1 := hg 0
    have e₁ : v099498 g' 1 = v099498 g 1 := hg 1
    refine ⟨g', ?_, congrArg w864189 e₁, (congrArg w135277 e₀).trans w199037, congrArg w135277 e₁, ?_⟩
    · rw [e₀, w864189, w964112, w246463]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem w981806 (i : ℕ) : w864189 (v099498 (1 : w234091 p j) i) = v724479 (p ^ (j + 1)) (w509575 i) :=
  w037283 w509575 i

theorem w533845 (g : w234091 p j) : w369767 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) :=
  w063112.w523873 (w606606 w509575 ![v099498 g 0, v099498 g 1] (by
    convert w618105 g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem w358161 (g : w234091 p j) (i : ℕ) : w369767 (w864189 (v099498 g i)) :=
  (w834876.1 (w606606 w509575 (fun _ : Fin 1 => v099498 g i)
    (linearIndependent_unique_iff.2 (w631508 g i)))).1 0

theorem w855205 {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂)) :
    ∃ σ : w328301, w205776 σ E₁ = w864189 (v099498 (1 : w234091 p j) 0) ∧ w205776 σ E₂ = w864189 (v099498 (1 : w234091 p j) 1) :=
  w063112.w058781 hE.1 (w533845 1).1
    (w063112.w664926 hE (w533845 1))

private theorem w523541 (q l : ℕ) : DependsOn (v724479 q l) ({v558972 q l} : Finset v642603) :=
  fun ω ω' h => by simp only [v724479, h (v558972 q l) (by simp)]

theorem w447907 {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂))
    {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep (v908891 E₁ E₂) Z) :
    ∃ σ : w328301, w205776 σ E₁ = w864189 (v099498 (1 : w234091 p j) 0) ∧ w205776 σ E₂ = w864189 (v099498 (1 : w234091 p j) 1) ∧
      w741361 p j (w205776 σ Z) := by
  have hq := w176721 p j
  obtain ⟨I₁, hI₁⟩ := w512847.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (v558972 (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (w063112.w934409 (insert (v558972 (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [w063112.w934409, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ w855532.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (v558972 (p ^ (j + 1) + 1) k) I₁ with w513829
  set N := Fintype.card (w063112.w934409 J) with w204067
  have hn : v558972 N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (w063112.w934409 {v558972 N k'}) = N :=
    w063112.w393041 (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have w049793 : (w036615.v114596 {v558972 N k'}).Is fun ω => e (w886509 {v558972 N k'} ω) :=
    w063112.w420725.2 (by rw [← w787874 {v558972 N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have w815779 : w369767 fun ω => e (w886509 {v558972 N k'} ω) := w063112.w692800 w049793 hcard
  obtain ⟨g, w101366, -⟩ := w063112.w036228 (Finset.disjoint_singleton_left.2 hn)
    w049793 (w063112.w420725.2 (w787874 J)) w815779 (w824000 J)
  have w455624 : DependsOn (w205776 g Z) ↑({v558972 N k'} : Finset v642603) := by
    refine w063112.w366782 (w063112.w963161 w049793) ?_
    rw [← w101366]
    have hJ' : DependsOn Z (J : Set v642603) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : w704569 Z (w886509 J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (w886509 J)) ω ω' := e
      rw [w787874] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have w578199 : ∀ l, DependsOn (w864189 (v099498 (1 : w234091 p j) l)) ↑({v558972 (p ^ (j + 1)) (w509575 l)} : Finset v642603) :=
    fun l => by rw [w981806]; exact w523541 _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have w658307 : Indep (v908891 (w864189 (v099498 (1 : w234091 p j) 0)) (w864189 (v099498 (1 : w234091 p j) 1))) (w205776 g Z) := by
    refine w188743 (w063112.w020749 (w578199 0) (w578199 1)) w455624
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := w533845 (1 : w234091 p j)
  obtain ⟨h, w185222, w945647⟩ := w063112.w058781 (Loc.v908891 (w369767.w205776 hE g).1 ⟨_, w455624⟩)
      (Loc.v908891 hU.1 ⟨_, w455624⟩)
    (w063112.w083852 (Indep.w205776 w512847 g) w658307
        (w063112.w664926 (w369767.w205776 hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{v558972 N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [w063112.w514767]; exact congrArg (fun F ω => (F ω).1) w185222
  · rw [w063112.w514767]; exact congrArg (fun F ω => (F ω).2) w185222
  · rw [w063112.w514767, w945647]; exact w455624
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem w575867 (σ : w328301) (x : W.M.F) : w225675 (σ • x) = w225675 x :=
  (congrArg (dist _) (w834850 σ).symm).trans (dist_smul σ x 0)

theorem w719615 {q y : w583508 W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 E₁ E₂)) (σ : w328301) (s) : σ • w501155 q y E₁ E₂ s = w501155 q y (w205776 σ E₁)
        (w205776 σ E₂) s := by
  have hl := w418397 hE s
  rw [w501155, w501155, w497732, hq σ _ (w063112.w812984 hl.1),
    hy σ _ (w063112.w949131 hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem w840217 {x : w583508 W (j + 1)} (hx : Eqv x) (g : w234091 p j) : (w636091 w509575 g 0).w932892 W
    (x (w864189 (v099498 g 1))) := by
  have hq := w176721 p j
  have w573381 : w205776 (w687699 (p ^ (j + 1)) w509575 g)⁻¹ (w864189 (v099498 g 1)) = w864189 (v099498 (1 : w234091 p j) 1) := by
    rw [← map_inv, w864189, w257700 w509575 hq]
    congr 1
    show (g⁻¹ * g).1 (v663444 1) = v663444 1
    rw [inv_mul_cancel]
    rfl
  change w117804 W {v558972 (p ^ (j + 1)) (w509575 0)} ((w687699 (p ^ (j + 1)) w509575 g)⁻¹ • x (w864189 (v099498 g 1)))
  rw [hx _ _ (w358161 g 1), w573381]
  have hl : w964890 {v558972 (p ^ (j + 1)) (w509575 1)} (x (w864189 (v099498 (1 : w234091 p j) 1))) :=
    v050344.w658189 (Eqv.v062926 hx (w358161 1 1))
      (by rw [w981806]; exact w523541 _ _)
  refine w964890.v187697 hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem w636820.v187697 {y : W.M.F} (hy : w636820 p j y) (i : ℕ) : (w636091 w509575 (1 : w234091 p j) i).w932892 W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change w117804 W {v558972 (p ^ (j + 1)) (w509575 i)} ((w687699 (p ^ (j + 1)) w509575 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact w964890.v187697 hI (Finset.disjoint_singleton_left.2 (hA _))

end w357961.w534253.w357961.w080701.w159237
