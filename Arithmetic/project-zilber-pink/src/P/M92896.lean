module

public import P.M32892

public import P.M72247

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (Is w511153 move v480196 w208856 top)
export _root_.w357961.w080701.w036615 (v385934 w623670 v910903)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w866709 w482408)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (smul)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (w205776)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701.w848504
export _root_.w357961.w080701.w848504 (w381257)
end w357961.w534253.w357961.w080701.w848504
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w302273 w660159 w070183 w583069 w560012 w651897)
export _root_.w357961.w080701 (w839758 w027568 w244004 w834876)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w302273
export _root_.w357961.w080701.w302273 (box w381257 w499190 smul)
end w357961.w534253.w357961.w080701.w302273
namespace w357961.w534253.w357961.w080701.w964890
export _root_.w357961.w080701.w964890 (mono)
end w357961.w534253.w357961.w080701.w964890
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (w205776)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w188164
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : w234091 p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem v847862 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev w676138 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w131897 → ZMod (p ^ (j + 1)) := v489398 _ ι (v099498 g l)

private theorem w117149 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) :
    w676138 ι g l = w205776 (w687699 _ ι g) (v724479 _ (ι l)) :=
  (w286819 (v847862 p j) ι g l).symm

private theorem w851228 (m : ℕ) (ω ω' : w131897) :
    v724479 (p ^ (j + 1)) m ω = v724479 _ m ω' ↔ ω (v558972 (p ^ (j + 1)) m) = ω' (v558972 _ m) := by
  have lt : ∀ ω : w131897, (ω (v558972 (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (v847862 p j))
  rw [v724479, v724479, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem w356523 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => v724479 q (ι l) ω) ↑(s.image fun l => v558972 q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem w029197 (ι : ℕ ↪ ℕ) (g : w234091 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    w369767 fun ω α => w676138 ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := w369767.w205776 (w750216 (v847862 p j) (i.trans ι)) (w687699 _ ι g)
  convert h using 1; funext ω α; exact congrFun (w117149 ι g (i α)) ω

theorem w925207 (ι : ℕ ↪ ℕ) (g : w234091 p j) (s : Finset ℕ) : w369767 fun ω (l : s) => w676138 ι g l ω :=
  w029197 ι g (Function.Embedding.subtype _)

theorem w081300 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w369767 (w676138 ι g l) :=
  (w834876.1 (w029197 ι g (Function.Embedding.punit l))).1 ()

theorem w243620 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : (w636091 ι g l).Is (w676138 ι g l) := by
  have h := w583069 (v847862 p j) (ι l)
  unfold w036615.Is at h ⊢; rw [w117149, w651897, h]; rfl

theorem w989463 (g' : w234091 p j) (l : ℕ) : w205776 (w687699 _ ι g') (w676138 ι g l) = w676138 ι (g' * g) l :=
  w257700 ι (v847862 p j) g' _

theorem w758725 (ι : ℕ ↪ ℕ) (g : w234091 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => w676138 ι g l ω) fun ω (l : t) => w676138 ι g l ω := by
  have key := Indep.w205776 (w188743 (w356523 (p ^ (j + 1)) ι s)
    (w356523 (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (w957760.1 e)).2 h))
    (w687699 _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (w117149 ι g l) ω

theorem w377228 {I : Finset v642603} {z : W.M.F} (h : w964890 I z)
    (hI : ∀ l, v558972 (p ^ (j + 1)) (ι l) ∉ I) (g : w234091 p j) : w687699 _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (w666990.w902114 g).exists
  refine h _ _ (w480470 ι (v847862 p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem w644083 (hg : w666990.w231743 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (w636091 ι g l).w662836 z) :
    w964890 (w490805 (p ^ (j + 1)) ι d) z := by
  have h1 := w964890.mono (I := {v558972 (p ^ (j + 1)) (ι l)}) (y := (w687699 _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (w825548.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using w964890.renaming h1 (w480470 ι (v847862 p j) hg)

def w441683 (W : w630197 p) (ι : ℕ ↪ ℕ) (g : w234091 p j) : Set W.M.F :=
  {z | ∀ l, w903466.w478944 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) z}

theorem w367691 : w848504 (w441683 W ι g) := by
  have o l := w036615.w224517 (W := W) (w636091 ι g l)
  refine ⟨fun l => by simp [w903466.w478944, w903466.w468558], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).w083920.1 ((o l).w426290 ((o l).w083920.2 (hz l)) c)
  · exact (o l).w083920.1
      ((o l).w867545 ((o l).w083920.2 (hx l)) ((o l).w083920.2 (hy l)))

private theorem w476762 {a : w328301} {I : Finset v642603} (h : Renaming a.1 I) :
    a • w457746 W I = w457746 W I :=
  (w036615.w787614 (B := ⟨a, I⟩) (B' := w036615.v114596 I) h.w901088.2).trans (one_smul _ _)

theorem w665064 {a : w328301} {I : Finset v642603} (h : Renaming a.1 I) :
    a • w851296 W (w886509 I) = w851296 W (w886509 I) ∧ a • w457746 W I = w457746 W I := by
  refine ⟨?_, w476762 h⟩
  rw [w700113 a ⟨I, w063112.w866709 I⟩]
  refine w715882 (fun _ _ e => (w063112.w482408 h (w063112.w866709 I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm w131897).symm ω) ((↑a : Equiv.Perm w131897).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem w022099 (a : w328301) (n n' : W.M.F) (b : ℝ) : a • w499190 n n' b = w499190 (a • n) (a • n') b := by
  unfold w499190; rw [w497732, w027568, w027568]

theorem w566959 (g' : w234091 p j) : w687699 _ ι g' • v821188 W ι g β = v821188 W ι (g' * g) β := by
  unfold v821188; rw [w093033]; refine w660159 fun l _ => ?_
  have hB : w636091 ι (g' * g) l = w036615.move (w687699 (p ^ (j + 1)) ι g') (w636091 ι g l) := by
    simp [w636091, w036615.move, map_mul]
  rw [hB, (w036615.w623670 _ _).1, (w036615.w623670 _ _).2, w022099]

theorem w354059 (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) :
    w964890 (w490805 (p ^ (j + 1)) ι d) (v821188 W ι g β) := by
  have hc := (w070183 (X := W.M.F) (w490805 (p ^ (j + 1)) ι d)).1
  unfold v821188; refine w848504.w381257 hc fun l hl => ?_
  have w760782 : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := w036615.w208856 (W := W) (w636091 ι g l)
  exact hc.box _ (hc.smul _ _ (w644083 hg w760782 ht)) _ (hc.smul _ _ (w644083 hg w760782 hn))

theorem w095821 (W : w630197 p) (j d : ℕ) : ∃ τ : w328301, ∀ (g : w234091 p j) (β : ℕ →₀ ℝ),
    w666990.w231743 g d → β.support ⊆ Finset.range d → τ • v821188 W w509575 g β = v821188 W w431635 g β := by
  obtain ⟨τ, hc, hm⟩ := w409774 (v847862 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold v821188; rw [w093033]; refine w660159 fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : w036615.move τ (w636091 w509575 g l) = ⟨w687699 _ w431635 g * τ, {v558972 (p ^ (j + 1)) (w509575 l)}⟩ := by
    simp [w636091, w036615.move, hc g hg]
  have ht : (w036615.move τ (w636091 w509575 g l)).top W = (w636091 w431635 g l).top W := by
    rw [hB]; unfold w036615.top w036615.v910903; simp [w636091, Subgroup.coe_mul, v973332.move_mul, h1]
  have hn : (w036615.move τ (w636091 w509575 g l)).v480196 W = (w636091 w431635 g l).v480196 W := by
    refine w036615.w787614 ?_
    rw [hB]; unfold w036615.w511153; simp [w636091, Subgroup.coe_mul, v973332.move_mul, h2]
  rw [w022099, ← (w036615.w623670 _ _).1, ← (w036615.w623670 _ _).2, ht, hn]

variable [W.IsDense]

private theorem w966453 {I : Finset v642603} {x : W.M.F} (h : w964890 I x) :
    w903466.w478944 (w851296 W (w886509 I)) (w457746 W I) x :=
  (w616543 I).w083920.1 h.w990904

private theorem w725551 {I J : Finset v642603} {x : W.M.F} (h : w964890 J x) (hd : Disjoint I J) :
    w903466.w478944 (w851296 W (w886509 I)) (w457746 W I) x :=
  (w616543 I).w083920.1 fun t => w560012 (h.v187697 hd t)

omit [W.IsDense] in
private theorem w056763 (r : w328301) {a b z : W.M.F} (hp : w903466.w478944 a b (r⁻¹ • z)) :
    w903466.w478944 (r • a) (r • b) z := by
  unfold w903466.w478944 at hp ⊢; rw [← smul_inv_smul r z, w446982, w446982]; exact hp

theorem w882598 {I : Finset v642603} {z : W.M.F} (h : w964890 I ((w687699 _ ι g)⁻¹ • z))
    (hI : ∀ l, v558972 (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {v558972 (p ^ (j + 1)) (ι l)}) : z ∈ w441683 W ι g := by
  intro l; rw [w036615.v385934]; apply w056763
  rcases hI l with hn | hsub
  · exact w725551 h (Finset.disjoint_singleton_left.2 hn)
  · exact w966453 (w964890.mono h hsub)

theorem w836147 {m : ℕ} {z : W.M.F} (h : (w636091 ι g m).w662836 z) : z ∈ w441683 W ι g := by
  refine w882598 (I := {v558972 (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : v558972 (p ^ (j + 1)) (ι l) = v558972 (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem w482560 {m : ℕ} {z : W.M.F} (h : v050344 (w676138 ι g m) z) : z ∈ w441683 W ι g := by
  refine w836147 (m := m) ?_
  have h' := v050344.smul h (w687699 _ ι g)⁻¹
  rw [w117149, ← w514767, inv_mul_cancel] at h'
  exact h'.w658189 (w418185 (Finset.mem_singleton_self _))

theorem w026069 {I : Finset v642603} {z : W.M.F} (h : w964890 I z)
    (hI : ∀ l, v558972 (p ^ (j + 1)) (ι l) ∉ I) (g : w234091 p j) : z ∈ w441683 W ι g :=
  w882598 (I := I) (by rwa [inv_smul_eq_iff.2 (w377228 h hI g).symm])
    fun l => Or.inl (hI l)

theorem w489154 (l : ℕ) (b : ℝ) :
    w302273 (w441683 W ι g) (w499190 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) b)
      fun z => b * w530770 z ((w636091 ι g l).top W) := by
  obtain ⟨h1, h2⟩ := w036615.w208856 (W := W) (w636091 ι g l)
  exact w302273.w499190 w367691 (w836147 h1) (w836147 h2) (fun z hz => hz l) b

theorem w588119 (ι : ℕ ↪ ℕ) (g : w234091 p j) (β : ℕ →₀ ℝ) : w302273 (w441683 W ι g) (v821188 W ι g β)
    fun z => β.sum fun l b => b * w530770 z ((w636091 ι g l).top W) :=
  (w302273.w381257 w367691 fun l _ => w489154 l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem w206218 : v821188 W ι g 0 = 0 := by simp [v821188]

theorem w137293 : v821188 W ι g (β + β') = v821188 W ι g β ⊞₂ v821188 W ι g β' :=
  (w588119 ι g _).v633342 (w302273.box w367691 (w588119 ι g β) (w588119 ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem w387669 (c : ℝ≥0) : v821188 W ι g ((c : ℝ) • β) = c • v821188 W ι g β := by
  refine (w588119 ι g _).v633342 (w302273.smul w367691 (w588119 ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem w745354 (l : ℕ) (b : ℝ) :
    v821188 W ι g (Finsupp.single l b) = w499190 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) b :=
  (w588119 ι g _).v633342 (w489154 l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem w847889 (l : ℕ) (c : ℝ≥0) :
    v821188 W ι g (Finsupp.single l c) = c • w851296 W (w676138 ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [w745354, (w243620 ι g l).top]; simp [w499190, h0, w903466.v720974]

theorem w768422 (s : Finset ℕ) :
    v821188 W ι g (∑ l ∈ s, Finsupp.single l 1) =
        w687699 _ ι g • w851296 W (w886509 (s.image fun l => v558972 (p ^ (j + 1)) (ι l))) ∧
      v821188 W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        w687699 _ ι g • w457746 W (s.image fun l => v558972 (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : w851296 W (w886509 (∅ : Finset v642603)) = 0 := by
      rw [← w246748 (W := W) ()]
      exact w715882 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : w457746 W (∅ : Finset v642603) = 0 := by
      have := w616543 (W := W) (∅ : Finset v642603)
      rwa [w560912.w880964, h0, w305512] at this
    simp [h0, h1, w834850, w206218]
  | insert a s ha ih =>
    have hd : Disjoint {v558972 (p ^ (j + 1)) (ι a)} (s.image fun l => v558972 (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (w957760.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w137293, w137293, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, w244004 hd, w839758 hd, w497732, w497732,
      w745354, w745354]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [w499190, w036615.v385934, w036615.v480196, w636091, hm, w903466.v720974]

theorem w764119 (hg : w666990.w231743 g d) :
    v821188 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = w851296 W (w886509 (w490805 (p ^ (j + 1)) ι d)) ∧
    v821188 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = w457746 W (w490805 (p ^ (j + 1)) ι d) := by
  have hr := w665064 (W := W) (w480470 ι (v847862 p j) hg)
  exact ⟨(w768422 _).1.trans hr.1, (w768422 _).2.trans hr.2⟩

theorem w484029 (s : Finset ℕ) :
    v821188 W ι g (∑ l ∈ s, Finsupp.single l 1) = w851296 W fun ω (l : s) => w676138 ι g l ω := by
  rw [(w768422 s).1, w700113 _ ⟨_, w063112.w866709 _⟩]
  refine w715882 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [w117149, w205776] at this ⊢
    exact (w851228 _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => v558972 (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [w117149, w205776] at this ⊢
    exact (w851228 _ _ _).2 this

end w357961.w534253.w357961.w080701.w188164
