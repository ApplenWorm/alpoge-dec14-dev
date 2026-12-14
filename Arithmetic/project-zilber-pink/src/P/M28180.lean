module

public import P.M11961
public import P.M11855

namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (v893965 w540025 w623948 w543049 w269777 w953222)
export _root_.w357961.w080701.w352282 (w047611)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w420725 w977788)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w112637 w525773 w665105 w070183 w831518 w264918)
export _root_.w357961.w080701 (w583069 w216583 w824000 w834876)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w176721 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem w374796 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : w131897 → R} (h : w369767 (v908891 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    w369767 (v908891 (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂])) := by
  convert w879404 h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [v957874, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem w166310 : w117678 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨w176721 p j⟩
  simp [w117678, ZMod.val_one]
section w289150
variable [W.IsDense] (D : v873289 W) {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
theorem w259899 (hp : 3 ≤ p) (h : w369767 (v908891 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i)) :
    w623087 (w532075 W (j + 1) E₁ ⊞₂ w532075 W (j + 1) E₂)
      (w901719 D (j + 1) γ (v957874 (g 0) ![E₁, E₂]) ⊞₂ w901719 D (j + 1) γ' (v957874 (g 1) ![E₁, E₂]))
      (w901719 D (j + 1) γ (v132842 (w117678 p 0 (g 0 0)) (w117678 p 0 (g 0 1)) E₁ E₂) ⊞₂
        w901719 D (j + 1) γ' (v132842 (w117678 p 0 (g 1 0)) (w117678 p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := w250976.1 (w374796 h hg)
  have := w667821 (D := D) (w037973 h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => w901719 D (j + 1) (![γ, γ'] α) (v957874 (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(w309439 hγ).eqv.v062926 u₀, (w309439 hγ').eqv.v062926 u₁])
    (fun α => w269777 _ _) hp
  simp [w075987, w540025] at this
  convert this using 2 <;>
  · unfold w901719
    refine w660159 fun i hi => ?_
    rw [w531014 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [w020511, v957874, Fin.sum_univ_two]
theorem w513883 (hp : 3 ≤ p) (h : w369767 (v908891 E₁ E₂)) : w623087 (w532075 W (j + 1) E₁ ⊞₂ w532075 W (j + 1) E₂)
    (w851296 W fun ω => E₁ ω + E₂ ω) (w851296 W (v132842 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := w480219 (W := W)
  have d₀ : w117678 p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [w117678]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := w250976.1 (w374796 h hg)
  have v₀ := (w250976.1 (w500738 one_ne_zero 1 h)).1
  have v₁ := (w250976.1 (w500738 one_ne_zero 0 h)).1
  have := w259899 D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => w485894.const 1)
    (fun _ => w485894.const 0)
  simp [w166310, d₀] at this u₀ u₁
  rw [w217297 D u₁, w217297 D v₁, w360789, w360789, w918709 u₀, w918709 v₀] at this
  convert this using 2
  funext ω
  simp [v957874, Fin.sum_univ_two]
end w289150

abbrev w652317 (p j l : ℕ) : v642603 := v558972 (p ^ (j + 1)) (w509575 l)
abbrev w694725 (p j l : ℕ) : w131897 → ZMod (p ^ (j + 1)) := w864189 (v663444 l : w617383 p j)
def w112442 (p j a b : ℕ) : Finset v642603 := {w652317 p j a} ∪ {w652317 p j b}

omit [Fact p.Prime] in
theorem w325307 {a b : ℕ} : w652317 p j a = w652317 p j b ↔ a = b :=
  ⟨fun e => w509575.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem w077818 (l : ℕ) : w694725 p j l = v724479 _ (w509575 l) := w037283 w509575 l
theorem w688438 (l : ℕ) : w135277 (v663444 l : w617383 p j) = Finsupp.single l 1 := by
  rw [w135277, Finsupp.mapRange_single, w166310]
theorem w140190 (l : ℕ) : w135277 (v663444 l : w617383 p j) ≠ 0 := by
  rw [w688438]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem w288083 (l : ℕ) : v893965 {w652317 p j l} (w694725 p j l) := by
  refine ⟨w501424 (w140190 l), ?_⟩
  rw [w077818]
  exact w583069 (w176721 p j) _
theorem w928487 {a b : ℕ} (h : a ≠ b) : v893965 (w112442 p j a b) (v908891 (w694725 p j a) (w694725 p j b)) :=
  (w288083 a).v908891 (w288083 b) (Finset.disjoint_singleton.2 fun e => h (w325307.1 e))
omit [Fact p.Prime] in
theorem w288986 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (w112442 p j a b) (w112442 p j c d) := by
  simp [w112442, w325307]
  tauto
structure v977017 (W : w630197 p) (j d : ℕ) (Ξ w264715 : W.M.F) : Prop where
  w224517 : w560912.w880964 Ξ w264715
  inv : ∀ x : W.M.F, w610132 x → w560912.w746031 Ξ w264715 x ∧ w530770 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, w964890 (w112442 p j a b) x →
    w964890 (w112442 p j a b) y →
    w831518 Ξ x y = w831518 (w532075 W (j + 1) (w694725 p j a) ⊞₂ w532075 W (j + 1) (w694725 p j b)) x y
  w117678 : ∀ (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, w485894 p (γ i)) → ∀ L, w369767 L →
    (∀ i < j + 1, w704569 (w117678 p i ∘ L) fun ω (α : Fin d) => w117678 p i (w694725 p j α ω)) →
    w560912.w746031 Ξ w264715 (w901719 D (j + 1) γ L)
  neg : ∀ I ⊆ w490805 (p ^ (j + 1)) w509575 d, w560912.w746031 Ξ w264715 (w457746 W I)

variable [W.IsDense]
theorem w599591 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w521195 (w532075 W n E) ∧ v050344 E (w532075 W n E) := by
  obtain ⟨E', -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  exact (w802348 (D := w480219.some) hE hB).2.1
theorem w996925 (W : w630197 p) [W.IsDense] (j d : ℕ) : ∃ Ξ w264715, v977017 W j d Ξ w264715 := by
  classical
  have hq := w176721 p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : w369767 fun ω (α : Fin d) => w694725 p j α ω := by
    simpa [w077818] using w750216 hq (Fin.valEmbedding.trans w509575)
  obtain ⟨w264715, w224517, ⟨w523740, w674531⟩, ⟨w768052, w253899⟩, -, w634215⟩ :=
    w713188 (W := W) hE (by simpa [w077818] using w216583 w509575 hq d)
  have w706241 := fun (y : W.M.F) => w112637 (p := y) w224517 ⟨w523740, w674531.w590214⟩ ⟨w768052, w253899.w590214⟩
  obtain ⟨D⟩ := w480219 (W := W)
  have w674759 : ∀ I, v893965 I (w886509 I) := fun I => ⟨w824000 I, w063112.w420725.2 (w787874 I)⟩
  have w122443 : ∀ I ⊆ w490805 (p ^ (j + 1)) w509575 d,
      w560912.w746031 (w075987 W (j + 1) fun α : Fin d => w694725 p j α) w264715 (w851296 W (w886509 I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (w706241 _ fun g => w866599
        (w063112.w977788 ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have w733344 := w288083 (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show w851296 W (w886509 ({w652317 p j l} ∪ I)) = _ from
        (w733344.v908891 (w674759 I) hd).is.top.trans (w878789 (w733344.v255836 (w674759 I) hd)).1]
      exact (w543049 w224517).box _ (w918709 (D := D) w733344.w405995 ▸ (w543049 w224517).w381257
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact w634215 i hi _ (((D.eqv _ (w485894.const 1)).v062926 (w733344.w405995.comp (w898873 hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have w119464 : ∀ α : ℕ, w964890 {w652317 p j α} (w532075 W (j + 1) (w694725 p j α)) := fun α =>
    (w288083 α).w658189 (w599591 (w288083 α).w405995).2
  refine ⟨_, w264715, w224517, fun x hx => (w706241 x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL w430034 => (w543049 w224517).w381257
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact w634215 i hi _ (((D.eqv _ (hγ i)).v062926 (hL.comp (w898873 hi))).mono (w430034 i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, w252960⟩ := w525773 (w834876.1 hE).2
      (x := fun α : Fin d => w532075 W (j + 1) (w694725 p j α)) fun α => w599591 ((w834876.1 hE).1 α)
    have cone : w848504 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := w062227.w573246 flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.w381257 (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [w360789, w305512] at this
    rw [w075987, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      w665105 flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      w665105 flat (by simp) fun i _ => mem i]
    refine (congrArg (w831518 · x y) this).trans (w623948
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => w652317 p j (α : ℕ)) ?_
      (w252960 _ (cone.w381257 fun α _ => mem α)) ((w070183 _).1.w381257 fun α hα =>
        (w119464 α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((w070183 _).1.box _ ((w119464 a).mono Finset.subset_union_left) _
        ((w119464 b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, w112442, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (w325307.1 e)), h₁ (Fin.ext (w325307.1 e))]
  ·
    rw [(w674759 (w490805 (p ^ (j + 1)) w509575 d \ I)).w841144 Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (w543049 w224517).box _ (w122443 _ Finset.sdiff_subset) _ ?_
    have top := (w224517.w584887 _).1 (w122443 _ subset_rfl)
    have p₁ := w047611 (w036615.w224517 _) (w036615.w626181 (W := W) w674531)
    have p₂ := w047611 (w036615.w224517 _) (w036615.w626181 (W := W) w253899)
    simp only [w903466.w478944, w953222,
      show ∀ I, (w036615.v114596 I).top W = w851296 W (w886509 I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, w224517.w584887, w044525 (w457746 W _), w044525 (w457746 W _)]
    rw [w044525 (w851296 W _), w044525 (w851296 W _)] at top
    linarith
end w357961.w534253.w357961.w080701.w352282
