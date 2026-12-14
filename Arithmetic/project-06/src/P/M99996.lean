module

public import P.M42762
public import P.M81284

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w176721 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem w374796 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : w131897 → R} (h : w369767 (v908891 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : w369767 (v908891 (v957874 (g 0) ![E₁, E₂]) (v957874 (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (w879404 (w037973 h) bij).comp (w546029 (finTwoArrowEquiv R))

section w289150
variable [W.IsDense] (D : v873289 W) {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
theorem w259899 (hp : 3 ≤ p) (h : w369767 (v908891 E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i)) :
    w623087 (w532075 W (j + 1) E₁ ⊞₂ w532075 W (j + 1) E₂)
      (w901719 D (j + 1) γ (v957874 (g 0) ![E₁, E₂]) ⊞₂ w901719 D (j + 1) γ' (v957874 (g 1) ![E₁, E₂]))
      (w901719 D (j + 1) γ (v132842 (w117678 p 0 (g 0 0)) (w117678 p 0 (g 0 1)) E₁ E₂) ⊞₂
        w901719 D (j + 1) γ' (v132842 (w117678 p 0 (g 1 0)) (w117678 p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := w250976.1 (w374796 h hg)
  have w740982 : ∀ α i, w485894 p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := w667821 (D := D) (w037973 h) g hg ![γ, γ'] w740982
    (fun α => w901719 D (j + 1) (![γ, γ'] α) (v957874 (g α) ![E₁, E₂]))
    (fun α => (w309439 (w740982 α)).eqv.v062926 ((Fin.forall_fin_two (p := fun α => w369767 (v957874 (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => w269777 _ _) hp
  rw [w075987, w540025, w540025, w540025] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (w381257 (Finset.range (j + 1)) fun i => D.w173384 (γ i) (w020511 i (g α) ![E₁, E₂])) =
      w901719 D (j + 1) γ (v132842 (w117678 p 0 (g α 0)) (w117678 p 0 (g α 1)) E₁ E₂) := fun α γ => w660159 fun i hi => by
    rw [w531014 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [w020511, v957874]
  rwa [e, e] at this

theorem w513883 (hp : 3 ≤ p) (h : w369767 (v908891 E₁ E₂)) : w623087 (w532075 W (j + 1) E₁ ⊞₂ w532075 W (j + 1) E₂)
    (w851296 W fun ω => E₁ ω + E₂ ω) (w851296 W (v132842 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := w480219 (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : w117678 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨w176721 p j⟩
    simp [w117678, ZMod.val_one]
  have zero : w117678 p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [w117678]
  obtain ⟨u, u', -⟩ := w250976.1 (w374796 h hg)
  have := w259899 D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => w485894.const 1) fun _ => w485894.const 0
  have e : v132842 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [v132842]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [w217297 D u', w217297 D (w250976.1 h).2.1, w360789, w360789, w918709 u,
    w918709 (w250976.1 (w500738 one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [v957874]
end w289150

abbrev w652317 (p j l : ℕ) : v642603 := v558972 (p ^ (j + 1)) (w509575 l)
abbrev w694725 (p j l : ℕ) : w131897 → ZMod (p ^ (j + 1)) := w864189 (v663444 l : w617383 p j)
def w112442 (p j a b : ℕ) : Finset v642603 := {w652317 p j a} ∪ {w652317 p j b}

omit [Fact p.Prime] in
theorem w325307 {a b : ℕ} : w652317 p j a = w652317 p j b ↔ a = b :=
  ⟨fun h => w509575.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem w077818 (l : ℕ) : w694725 p j l = v724479 _ (w509575 l) := w037283 _ l
theorem w688438 (l : ℕ) : w135277 (v663444 l : w617383 p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨w176721 p j⟩
  simp [w135277, w117678, ZMod.val_one]
theorem w140190 (l : ℕ) : w135277 (v663444 l : w617383 p j) ≠ 0 := by simp [w688438]
theorem w288083 (l : ℕ) : v893965 {w652317 p j l} (w694725 p j l) :=
  ⟨w501424 (w140190 l), w077818 (p := p) (j := j) l ▸ w583069 (w176721 p j) _⟩
theorem w928487 {a b : ℕ} (h : a ≠ b) : v893965 (w112442 p j a b) (v908891 (w694725 p j a) (w694725 p j b)) :=
  (w288083 a).v908891 (w288083 b) (by simpa [w325307] using h)
omit [Fact p.Prime] in
theorem w288986 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (w112442 p j a b) (w112442 p j c d) := by
  simp only [w112442, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, w325307]
  tauto

structure v977017 (W : w630197 p) (j d : ℕ) (Ξ w264715 : W.M.F) : Prop where
  w224517 : w560912.w880964 Ξ w264715
  inv : ∀ x : W.M.F, w610132 x → w560912.w746031 Ξ w264715 x ∧ w530770 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, w964890 (w112442 p j a b) x → w964890 (w112442 p j a b) y →
    w831518 Ξ x y = w831518 (w532075 W (j + 1) (w694725 p j a) ⊞₂ w532075 W (j + 1) (w694725 p j b)) x y
  w117678 : ∀ (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, w485894 p (γ i)) → ∀ L, w369767 L →
    (∀ i < j + 1, w704569 (w117678 p i ∘ L) fun ω (α : Fin d) => w117678 p i (w694725 p j α ω)) →
    w560912.w746031 Ξ w264715 (w901719 D (j + 1) γ L)
  neg : ∀ I ⊆ w490805 (p ^ (j + 1)) w509575 d, w560912.w746031 Ξ w264715 (w457746 W I)

variable [W.IsDense]
theorem w599591 {n : ℕ} {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w521195 (w532075 W n E) ∧ v050344 E (w532075 W n E) := by
  obtain ⟨D⟩ := w480219 (W := W)
  obtain ⟨E', -, i⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 i.symm
  exact (w802348 (D := D) hE hB).2.1

theorem w996925 (W : w630197 p) [W.IsDense] (j d : ℕ) : ∃ Ξ w264715, v977017 W j d Ξ w264715 := by
  have hE : w369767 fun ω (α : Fin d) => w694725 p j α ω := w407738 (1 : w234091 p j) Fin.valEmbedding
  have hB : (w036615.v114596 (w490805 (p ^ (j + 1)) w509575 d)).Is fun ω (α : Fin d) => w694725 p j α ω := by
    simpa only [w077818] using w216583 w509575 (w176721 p j) d
  obtain ⟨w264715, w224517, w943557, w234234, -, w117678⟩ := w713188 (W := W) hE hB
  have w596062 : ∀ l, w521195 (w532075 W (j + 1) (w694725 p j l)) ∧ v050344 (w694725 p j l) (w532075 W (j + 1) (w694725 p j l)) := fun l =>
    w599591 (w288083 l).w405995
  have w837522 : ∀ (D : v873289 W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, w485894 p (γ i)) → ∀ L, w369767 L →
      (∀ i < j + 1, w704569 (w080701.w117678 p i ∘ L) fun ω (α : Fin d) => w080701.w117678 p i (w694725 p j α ω)) →
      w560912.w746031 (w075987 W (j + 1) fun α : Fin d => w694725 p j α) w264715 (w901719 D (j + 1) γ L) := fun D γ hγ L hL h =>
    (w543049 w224517).w381257 fun i hi => w117678 i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).v062926 (hL.comp (w898873 (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, w264715, w224517, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, w837522, fun I hI => ?_⟩
  · have := w112637 w224517 ⟨w943557.1, w943557.2.w590214⟩ ⟨w234234.1, w234234.2.w590214⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, w252960⟩ := w525773 (w834876.1 hE).2 fun α : Fin d => w596062 α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : w848504 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have w713276 : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using w713276), Finset.insert_erase (Finset.mem_univ _)]
    rw [w075987, e, w665105 flat (by simp [s, w713276.symm]) fun i _ => mem i,
      w665105 flat (by simp [s]) fun i _ => mem i,
      ← flat.v084743 (mem _) (mem _) (cone.w381257 fun i _ => mem i)]
    refine w623948 (J := s.image fun α : Fin d => w652317 p j α) ?_ (w252960 _ (cone.w381257 fun i _ => mem i))
      ((w070183 _).1.w381257 fun α hα => ((w288083 α).w658189 (w596062 α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((w070183 _).1.box _ (((w288083 a).w658189 (w596062 a).2).mono Finset.subset_union_left) _
        (((w288083 b).w658189 (w596062 b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [w325307, s, Fin.ext_iff]
  · obtain ⟨D⟩ := w480219 (W := W)
    have all : w560912.w746031 _ w264715 (w457746 W (w490805 (p ^ (j + 1)) w509575 d)) := (w224517.w584887 _).2 (by
      rw [← w953222, ← w903466.w478944.w772878 (v431133 _) (w044284 w943557.2).symm (w044284 w234234.2).symm, w224517,
        w087532])
    have step : ∀ J ⊆ w490805 (p ^ (j + 1)) w509575 d, Disjoint I J →
        w560912.w746031 (w075987 W (j + 1) fun α : Fin d => w694725 p j α) w264715 (w457746 W (I ∪ J)) →
        w560912.w746031 (w075987 W (j + 1) fun α : Fin d => w694725 p j α) w264715 (w457746 W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(w288083 (p := p) (j := j) l).w841144 (by simp [hn, hd.1]), ← w918709 (D := D) (w288083 l).w405995]
        refine (w543049 w224517).box _ (w837522 D _ (fun _ => w485894.const 1) _ (w288083 l).w405995
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end w357961.w080701.w352282
