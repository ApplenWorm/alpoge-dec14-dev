module

public import P.M96762
import P.M52599

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace w357961.w080701.w188164
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : w234091 p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w326862 {q : ℕ} (a : ℕ →₀ ZMod q) (ω : w131897) :
    v489398 q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => v724479 q (ι l) ω) a := rfl

theorem w014382 {R : Type} [CommRing R] (g : w666990 R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem w227578 {R : Type} [CommRing R] [Nontrivial R] {g g' : w666990 R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (w014382 g s)
  let b' := (Module.Basis.span (w014382 g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem w613537 (hg : w666990.w231743 g d) : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 (1 : w234091 p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (v099498 (1 : w234091 p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (v099498 g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (w617383 p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem w597249 {a : w617383 p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s)) :
    w704569 (v489398 _ ι a) fun ω (l : s) => w676138 ι g l ω := fun ω ω' e => by
  rw [w326862, w326862]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem w374796 {R : Type} [CommRing R] [Fintype R] {E : σ → w131897 → R} (hE : w369767 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : w369767 fun ω α => v957874 (M α) E ω :=
  hE.comp (w904530 M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem w644385 {R : Type} [AddCommGroup R] [Fintype R] {E : σ → w131897 → R} (hE : w369767 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : w369767 (v908891 (E a) (E b)) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure w759782 (x : w583508 W (j + 1)) (m : ℝ) : Prop where
  w228972 : w762319 x
  flat : Le x x
  w963061 : Le x (w851296 W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, w369767 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, w369767 E → w530770 (w851296 W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : w583508 W (j + 1)) (g : w234091 p j) (s : Finset ℕ) : W.M.F := w381257 s fun l => x (w676138 ι g l)

variable {x y : w583508 W (j + 1)} {m : ℝ}
theorem w742412 (hx : Eqv x) (g' : w234091 p j) : w687699 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, w093033]
  exact w660159 fun l _ => by rw [hx _ _ (w081300 ι g l), w989463]
theorem w840221 (hx : Eqv x) (hg : w666990.w231743 g d) : w964890 (w490805 (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (w070183 _).1.w381257 fun l hl =>
    (hx.v062926 (w081300 ι g l)).w658189 (w968086 ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem w394632 {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G) :
    w759782 (G.up (j + 1)) (j * v489123 η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.w649889 h j.le_succ
  ⟨a, b, c, d, e⟩

theorem w079459 (hx : w762319 x) {E : σ → w131897 → ZMod (p ^ (j + 1))} (hE : w369767 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y :=
  let ⟨one, ind⟩ := w834876.1 hE
  w525773 ind fun α => ⟨hx.w252960 _ (one α), hx.eqv.v062926 (one α)⟩

theorem w540612 (hx : w759782 x m) {E : σ → w131897 → ZMod (p ^ (j + 1))} (hE : w369767 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (w381257 Finset.univ fun α => x (v957874 (M α) E)) = w381257 Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (w381257 Finset.univ fun α => x (v957874 (M α) E)) = w381257 Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := w079459 hx.w228972 (w374796 hE unit)
    obtain ⟨w896557, w606234, mem', -⟩ := w079459 hx.w228972 (w374796 hE unit')
    have row : v957874 (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => v957874 (M a) E ω + n • v957874 (M b) E ω := by
      funext ω
      simp [v957874, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.w540025 hab mem, w606234.w540025 hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.v246168 hx.w228972.eqv hx.w228972.eqv n (w644385 (w374796 hE unit) hab)]
    refine congrArg _ (w660159 fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (w922614 ∅ P ⟨isUnit_one, w660159 fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [v957874, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (w660159 fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((w834876.1 (w374796 hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [v957874, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem w377266 (hx : w762319 x) (ι : ℕ ↪ ℕ) (g : w234091 p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ l ∈ s, x (w676138 ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y :=
  (w079459 hx (w925207 ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem w973443 (hx : w759782 x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨v847862 p j⟩
  obtain ⟨i, M, hM, row⟩ := w227578 e
  obtain ⟨𝒦, flat, mem, -⟩ := w377266 hx.w228972 ι g s
  obtain ⟨w896557, w606234, mem', -⟩ := w377266 hx.w228972 ι g' s'
  have left : V ι x g s = w381257 Finset.univ fun α : s => x (w676138 ι g α) :=
    flat.w159539 mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => w530770 z (x (w676138 ι g l))).symm
  have right : V ι x g' s' = w381257 Finset.univ fun α : s => x (w676138 ι g' (i α)) :=
    w606234.w159539 mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => w530770 z (x (w676138 ι g' l))).symm.trans
        (i.sum_comp fun α => w530770 z (x (w676138 ι g' α))).symm
  rw [left, right, ← w540612 hx (w925207 ι g s) hM]
  refine w660159 fun α _ => congrArg x (funext fun ω => ?_)
  rw [w676138, v099498, row, w326862, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem w556411 (hx : w759782 x m) (hg : w666990.w231743 g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  w973443 hx (w613537 hg).symm

theorem w458071 (hx : w762319 x) : w521195 (V ι x g s) :=
  let ⟨_, flat, mem, w252960⟩ := w377266 hx ι g s
  w252960 _ (flat.w298875 mem)
theorem w970308 (hx : Eqv x) : V ι x g s ∈ w441683 W ι g :=
  w367691.w381257 fun l _ => w482560 (hx.v062926 (w081300 ι g l))

theorem w850226 (hx : w762319 x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : v050344 (w676138 ι g i) u) :
    w530770 (V ι x g s) u = w530770 (x (w676138 ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := w377266 hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (w676138 ι g i) := by
    rw [w661912, V, V, ← w665105 (u := fun l => x (w676138 ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => w676138 ι g l ω) (w676138 ι g i) :=
    (w758725 ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : v050344 (fun ω (l : s.erase i) => w676138 ι g l ω) (V ι x g (s.erase i)) :=
    (w140289 _).1.w381257 fun l hl => (hx.eqv.v062926 (w081300 ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (w986775 ind (x' := 0) (w458071 hx) (fun _ _ => (w468558 _).le) (by simpa using w458071 hx) fix
    (w140289 _).1.zero (hx.eqv.v062926 (w081300 ι g i)) hu).2.1
  rw [split, ← w305512 u, this, w087532, zero_add, w305512]

theorem w121152 (hx : w759782 x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    w530770 (V ι x g s) (v821188 W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(w588119 ι g β).w360990 _ (w970308 hx.w228972.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(w243620 ι g l).top, w850226 hx.w228972 (hβ hl) (w866599 (w081300 ι g l).1), w044525,
    hx.mass _ (w081300 ι g l)]

theorem w405296 : v821188 W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (w851296 W) g s := by
  refine (w588119 ι g _).v633342 (w302273.w381257 w367691 fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := w588119 (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [w847889, one_smul] at this

theorem w201865 (hx : w762319 x) (hy : w762319 y) {A B : ℕ → w131897 → ZMod (p ^ (j + 1))}
    (h : w369767 (v908891 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (w381257 s fun l => x (A l)) ⊞₂ (w381257 s fun l => y (B l)) = w381257 s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : w369767 fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (w546029 (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := w834876.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := w525773 ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.w252960 _ (one (.inl l)), hx.eqv.v062926 (one (.inl l))⟩, ⟨hy.w252960 _ (one (.inr l)), hy.eqv.v062926 (one (.inr l))⟩])
  exact (flat.w761187 (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem w767033 (hx : w759782 x m) {τ : w328301} (hτ : w085080 (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V w509575 x 1 (Finset.range d) ⊞₂ w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) =
      V w431635 x 1 (Finset.range d) ⊞₂ w851296 W (w886509 (w490805 (p ^ (j + 1)) w509575 d)) := by
  have one : w666990.w231743 (1 : w234091 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, w676138 ι (1 : w234091 p j) l = v724479 _ (ι l) := w037283
  have w489123 := w160262 (w105570 (v847862 p j) (Finset.range d))
  have w043798 : τ • V w509575 x 1 (Finset.range d) =
      w381257 (Finset.range d) fun l => x fun ω => v724479 _ (w431635 l) ω + v724479 _ (w509575 l) ω := by
    rw [V, w093033]
    refine w660159 fun l hl => ?_
    rw [hx.w228972.eqv _ _ (w081300 w509575 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [w043798, ← (w764119 one).1, w405296, V, V]
  simp only [co]
  rw [w201865 (A := fun l => v724479 _ (w431635 l)) hx.w228972 w236607 w489123,
    w201865 (A := fun l ω => v724479 _ (w431635 l) ω + v724479 _ (w509575 l) ω) hx.w228972 w236607 (w440379 w489123)]
  refine w660159 fun l _ => hx.w963061 _ _ ?_
  exact w644385 (w750216 (v847862 p j) ⟨![w431635 l, w509575 l], by simp [Function.Injective, Fin.forall_fin_two,
    w970262, (w970262 l l).symm]⟩) (zero_ne_one' (Fin 2))

end w357961.w080701.w188164
