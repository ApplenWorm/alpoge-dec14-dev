module

public import P.M03472
public import P.M72247

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w188164
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : w234091 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem v847862 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev w676138 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w131897 → ZMod (p ^ (j + 1)) := v489398 _ ι (v099498 g l)

theorem w029197 (ι : ℕ ↪ ℕ) (g : w234091 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    w369767 fun ω α => w676138 ι g (i α) ω := by
  have := (w750216 (v847862 p j) (i.trans ι)).w205776 (w687699 _ ι g)
  simp only [← w286819 (v847862 p j)]
  exact this
theorem w925207 (ι : ℕ ↪ ℕ) (g : w234091 p j) (s : Finset ℕ) : w369767 fun ω (l : s) => w676138 ι g l ω :=
  w029197 ι g (Function.Embedding.subtype _)
theorem w081300 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : w369767 (w676138 ι g l) :=
  (w834876.1 (w925207 ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem w243620 (ι : ℕ ↪ ℕ) (g : w234091 p j) (l : ℕ) : (w636091 ι g l).Is (w676138 ι g l) := by
  rw [w036615.Is, w676138, ← w286819 (v847862 p j), w651897, w583069 (v847862 p j)]
  rfl
theorem w989463 (g' : w234091 p j) (l : ℕ) : w205776 (w687699 _ ι g') (w676138 ι g l) = w676138 ι (g' * g) l :=
  w257700 ι (v847862 p j) g' _
theorem w758725 (ι : ℕ ↪ ℕ) (g : w234091 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => w676138 ι g l ω) fun ω (l : t) => w676138 ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => v724479 (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => v558972 (p ^ (j + 1)) (ι l) : Finset v642603) : Set v642603) := fun s _ _ e =>
    funext fun l => w418185 (Finset.mem_image_of_mem (fun l => v558972 _ (ι l)) l.2) e
  have := (w188743 (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (w957760.1 e)).2 h)).w205776 (w687699 _ ι g)
  simp only [← w286819 (v847862 p j)]
  exact this

theorem w377228 {I : Finset v642603} {z : W.M.F} (h : w964890 I z) (hI : ∀ l, v558972 (p ^ (j + 1)) (ι l) ∉ I)
    (g : w234091 p j) : w687699 _ ι g • z = z :=
  let ⟨d, hd⟩ := (w666990.w902114 g).exists
  h _ _ (w480470 ι (v847862 p j) hd) (w689074 hI d)
theorem w644083 (hg : w666990.w231743 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (w636091 ι g l).w662836 z) :
    w964890 (w490805 (p ^ (j + 1)) ι d) z := by
  have := (w964890.mono h (Finset.singleton_subset_iff.2 (w825548.2 ⟨l, hl, rfl⟩))).renaming
    (w480470 ι (v847862 p j) hg)
  exact smul_inv_smul (w687699 _ ι g) z ▸ this

def w441683 (W : w630197 p) (ι : ℕ ↪ ℕ) (g : w234091 p j) : Set W.M.F :=
  {z | ∀ l, w903466.w478944 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) z}
theorem w367691 : w848504 (w441683 W ι g) :=
  ⟨fun _ => w858241 _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (w036615.w224517 _) (hy l)⟩

theorem w665064 {a : w328301} {I : Finset v642603} (h : Renaming a.1 I) :
    a • w851296 W (w886509 I) = w851296 W (w886509 I) ∧ a • w457746 W I = w457746 W I :=
  ⟨(w036615.v385934 ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (w142571.F Y)) h.w901088.1),
    (w036615.w787614 (B := ⟨a, I⟩) (B' := w036615.v114596 I) h.w901088.2).trans (one_smul _ _)⟩
theorem w022099 (a : w328301) (n n' : W.M.F) (b : ℝ) : a • w499190 n n' b = w499190 (a • n) (a • n') b := by
  rw [w499190, w497732, smul_comm, smul_comm a, w499190]
theorem w566959 (g' : w234091 p j) : w687699 _ ι g' • v821188 W ι g β = v821188 W ι (g' * g) β := by
  rw [v821188, w093033]
  refine w660159 fun l _ => ?_
  rw [w022099, ← (w036615.w623670 _ _).1, ← (w036615.w623670 _ _).2, w636091, w636091, map_mul]
  rfl
theorem w354059 (hg : w666990.w231743 g d) (hβ : β.support ⊆ Finset.range d) :
    w964890 (w490805 (p ^ (j + 1)) ι d) (v821188 W ι g β) :=
  have cone := (w070183 (X := W.M.F) (w490805 (p ^ (j + 1)) ι d)).1
  cone.w381257 fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (w644083 hg hl' (w036615.w208856 _).1)) _
      (cone.smul _ _ (w644083 hg hl' (w036615.w208856 _).2))
theorem w095821 (W : w630197 p) (j d : ℕ) : ∃ τ : w328301, ∀ (g : w234091 p j) (β : ℕ →₀ ℝ), w666990.w231743 g d →
    β.support ⊆ Finset.range d → τ • v821188 W w509575 g β = v821188 W w431635 g β := by
  obtain ⟨τ, comm, move⟩ := w409774 (v847862 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [v821188, w093033]
  refine w660159 fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((w636091 w509575 g l).move τ).v910903 = (w636091 w431635 g l).v910903 := by
    rw [w036615.v910903, w036615.move, w636091, comm g hg, Subgroup.coe_mul, v973332.move_mul, e]; rfl
  have w511153 : ((w636091 w509575 g l).move τ).w511153 = (w636091 w431635 g l).w511153 := by
    rw [w036615.w511153, w036615.move, w636091, comm g hg, Subgroup.coe_mul, v973332.move_mul, e']; rfl
  rw [w022099, ← (w036615.w623670 _ _).1, ← (w036615.w623670 _ _).2, w036615.w787614 w511153, w036615.top, var, ← w036615.top]

variable [W.IsDense]
theorem w882598 {I : Finset v642603} {z : W.M.F} (h : w964890 I ((w687699 _ ι g)⁻¹ • z))
    (hI : ∀ l, v558972 (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {v558972 (p ^ (j + 1)) (ι l)}) : z ∈ w441683 W ι g := fun l =>
  ((w036615.w224517 _).w584887 z).1 ((hI l).elim
    (fun hl => w036615.w043260 (h.v187697 (Finset.disjoint_singleton_left.2 hl))) fun hl => w036615.w626181 (h.mono hl))
theorem w836147 {m : ℕ} {z : W.M.F} (h : (w636091 ι g m).w662836 z) : z ∈ w441683 W ι g :=
  w882598 h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (w957760.1 (Finset.mem_singleton.1 e)))
theorem w482560 {m : ℕ} {z : W.M.F} (h : v050344 (w676138 ι g m) z) : z ∈ w441683 W ι g :=
  w836147 (h.on (w243620 ι g m).ge)
theorem w026069 {I : Finset v642603} {z : W.M.F} (h : w964890 I z) (hI : ∀ l, v558972 (p ^ (j + 1)) (ι l) ∉ I)
    (g : w234091 p j) : z ∈ w441683 W ι g :=
  w882598 (I := I) (by rwa [← map_inv, w377228 h hI]) fun l => .inl (hI l)

theorem w489154 (l : ℕ) (b : ℝ) : w302273 (w441683 W ι g) (w499190 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) b)
    fun z => b * w530770 z ((w636091 ι g l).top W) :=
  w302273.w499190 w367691 (w836147 (w036615.w208856 _).1) (w836147 (w036615.w208856 _).2) (fun _ hz => hz l) b
theorem w588119 (ι : ℕ ↪ ℕ) (g : w234091 p j) (β : ℕ →₀ ℝ) : w302273 (w441683 W ι g) (v821188 W ι g β)
    fun z => β.sum fun l b => b * w530770 z ((w636091 ι g l).top W) :=
  w302273.w381257 w367691 fun l _ => w489154 l (β l)

omit [W.IsDense] in
theorem w206218 : v821188 W ι g 0 = 0 := w715694 _
theorem w137293 : v821188 W ι g (β + β') = v821188 W ι g β ⊞₂ v821188 W ι g β' :=
  (w588119 ι g _).v633342 ((w588119 ι g β).box w367691 (w588119 ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem w387669 (c : ℝ≥0) : v821188 W ι g ((c : ℝ) • β) = c • v821188 W ι g β :=
  (w588119 ι g _).v633342 ((w588119 ι g β).smul w367691 c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem w745354 (l : ℕ) (b : ℝ) :
    v821188 W ι g (Finsupp.single l b) = w499190 ((w636091 ι g l).top W) ((w636091 ι g l).v480196 W) b :=
  (w588119 ι g _).v633342 (w489154 l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem w847889 (l : ℕ) (c : ℝ≥0) : v821188 W ι g (Finsupp.single l c) = c • w851296 W (w676138 ι g l) := by
  rw [w745354, w499190, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), w903466.v720974,
    w360789, (w243620 ι g l).top]

theorem w768422 (s : Finset ℕ) :
    v821188 W ι g (∑ l ∈ s, Finsupp.single l 1) = w687699 _ ι g • w851296 W (w886509 (s.image fun l => v558972 (p ^ (j + 1)) (ι l))) ∧
    v821188 W ι g (∑ l ∈ s, Finsupp.single l (-1)) = w687699 _ ι g • w457746 W (s.image fun l => v558972 (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : w851296 W (w886509 ∅) = 0 :=
      (w715882 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (w246748 ())
    have neg : w457746 W ∅ = 0 := by simpa [w560912.w880964, top] using w616543 (W := W) ∅
    simp [w206218, top, neg, w834850]
  | insert a s ha ih =>
    have hd : Disjoint {v558972 (p ^ (j + 1)) (ι a)} (s.image fun l => v558972 (p ^ (j + 1)) (ι l)) := by
      simpa [w957760] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w137293, w137293, ih.1, ih.2, w745354, w745354,
      Finset.image_insert, Finset.insert_eq, w244004 hd, w839758 hd, w497732, w497732, w036615.v385934]
    simp [w499190, w636091, w036615.v480196, Real.toNNReal_of_nonpos]
theorem w764119 (hg : w666990.w231743 g d) :
    v821188 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = w851296 W (w886509 (w490805 (p ^ (j + 1)) ι d)) ∧
    v821188 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = w457746 W (w490805 (p ^ (j + 1)) ι d) :=
  have fixed := w665064 (W := W) (w480470 ι (v847862 p j) hg)
  ⟨(w768422 _).1.trans fixed.1, (w768422 _).2.trans fixed.2⟩
theorem w484029 (s : Finset ℕ) :
    v821188 W ι g (∑ l ∈ s, Finsupp.single l 1) = w851296 W fun ω (l : s) => w676138 ι g l ω := by
  have names : w851296 W (w886509 (s.image fun l => v558972 (p ^ (j + 1)) (ι l))) =
      w851296 W fun ω (l : s) => v724479 (p ^ (j + 1)) (ι l) ω := by
    refine w715882 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      w418185 (Finset.mem_image_of_mem (fun l => v558972 _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have w118672 : Setoid.ker (v724479 (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [w583069 (v847862 p j)] at w118672
    exact congrFun w118672 ⟨_, Finset.mem_singleton_self _⟩
  rw [(w768422 s).1, names]
  simp only [← w286819 (v847862 p j)]
  exact w700113 _ (w750216 (v847862 p j) ((Function.Embedding.subtype _).trans ι)).1

end w357961.w080701.w188164
