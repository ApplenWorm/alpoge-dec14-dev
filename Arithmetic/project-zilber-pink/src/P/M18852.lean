import P.M35966
set_option autoImplicit false
namespace v805736.w446365
open Set w810138.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem w844588 {W : Set A} : v556251 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, w747348, w583709, w462446⟩ := h2 x u.1 n; w583709 (u.2 f ⟨w747348, w462446⟩)⟩⟩
theorem w359857 {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, v556251 X 𝓕 (W i)) :
    v556251 X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := w844588.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, w747348, w583709, w462446⟩ := (w844588.1 (h i hi)).2 x u b
  exact ⟨f, w747348, w583709, fun σ v => w462446 σ (v.2 i hi)⟩⟩
def w888555 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, v556251 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def v893965 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, w989219 X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, v556251 X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem w119531 : w888555 X 𝓕 ↔ WellFoundedLT {W // v556251 X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z w512847 l => l.not_ge (m ⟨Z, w512847, rfl⟩ l.le)⟩
  · obtain ⟨Z, w512847, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, w512847, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure v748001 (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : w703726 a ⊤ X
  fin : Λ.FiniteIndex
  empty : v556251 X 𝓕 ∅
  union : ∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → v556251 X 𝓕 (Y ∪ Z)
  mv : ∀ W, v556251 X 𝓕 W → ∀ γ, v556251 X 𝓕 (a γ '' W)
  inv : ∀ W, v556251 X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a ⊤ W = W

variable (c : v748001 a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem v748001.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem v748001.v651521 (h : v556251 X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := w253824 h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((w025728 c.act trivial w).superset u))
theorem v748001.w590779 : w104775 a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.v651521 h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem v748001.v609327 (h : v556251 X 𝓕 W) : v556251 X 𝓕' (v609327 a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, w182079 c.act (w253824 h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, v556251 X 𝓕 Y) → v556251 X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [w832220]
  exact k _ (c.w590779 W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem v748001.w850618 (h : w888555 X 𝓕') : w888555 X 𝓕 := by
  have := c.fin
  have := w119531.1 h
  let Φ : {W // v556251 X 𝓕 W} → Set (G ⧸ Λ) → {W // v556251 X 𝓕' W} := fun W I =>
    ⟨_, c.v609327 (w359857 (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => w081381 fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine w119531.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := w253824 W.2
  have w' := w253824 W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (w997941 c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // v556251 X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.v651521 V.2 1).trans ((image_congr fun x u => (c.act x (w253824 V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.v651521 W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem v748001.strict (h : w888555 X 𝓕) {Y Z : Set A} (hY : v556251 X 𝓕 Y) (w512847 : w989219 X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ w810138.F.v609327 a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := w825818 c.empty c.union w512847 (c.w590779 Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (w832220 (a := a) (Γ := ⊤) Y ▸ u)
  have y := w253824 hY
  have z := w253824 w512847.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z w512847.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (w050796 c.act trivial y).subset)
  exact (w050796 c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (w050796 c.act trivial y).subset)
theorem v748001.v121055 (h : w989219 X 𝓕 W) : w989219 X 𝓕' (w810138.F.v609327 a ⊤ W) :=
  have s := w997941 c.act (w253824 h.1)
  ⟨c.v609327 h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (w081381 l).trans ((c.cl Y).1 y).2.subset) fun l => (w081381 l).trans ((c.cl Z).1 z).2.subset⟩
theorem v748001.w318652 (h : w888555 X 𝓕') (b : BddAbove (v043199 X 𝓕' X)) : w937705 X 𝓕 :=
  ⟨c.empty, c.union, c.w850618 h, BddAbove.mono (s := v043199 X 𝓕 X) (t := v043199 X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => w810138.F.v609327 a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (w081381 (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.w850618 h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((w997941 c.act (f2 j).2).trans u)), fun i => ⟨c.v121055 (f2 i).1, w212374 c.act (f2 i).2⟩⟩) b⟩
theorem v748001.gen (n1 : w966260) (n : w937705 X 𝓕) (h : v893965 X 𝓕') : v893965 X 𝓕 := fun V v 𝒵 w617143 w020316 u => by
  have i := fun Z w512847 => (n1 A X 𝓕 n).1 V Z v.1 (w020316 Z w512847)
  obtain ⟨_, ⟨Z, w512847, rfl⟩, b⟩ := h _ (c.v121055 v) _ (w617143.image fun Z => w810138.F.v609327 a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z w512847 => c.v609327 (i Z w512847))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, w512847, m⟩ := u hx; ⟨_, ⟨Z, w512847, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, w512847, (c.strict n.wf (i Z w512847) v inter_subset_left
    ((w997941 c.act (w253824 v.1)).trans b)).trans inter_subset_right⟩
theorem v748001.opt (n1 : w966260) (n : w937705 X 𝓕) {w060384 w203621 : Set A → Prop} (s1 : ∀ S, w060384 S → ∀ γ ∈ (⊤ : Subgroup G), w060384 (a γ '' S))
    (s2 : ∀ S', w203621 S' ↔ ∃ S, w060384 S ∧ S' = w810138.F.v609327 a ⊤ S) (w624511 : w755641 X 𝓕 w060384) (h : w485932 X 𝓕' w203621) :
    w485932 X 𝓕 w060384 := fun V₀ v₀ => by
  by_contra w757149
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | w989219 X 𝓕 V ∧ ¬ {W | w061664 X 𝓕 w060384 V W}.Finite} ⟨V₀, v₀, w757149⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have w833695 := fun {W} (w : w989219 X 𝓕 W) => w997941 c.act (w253824 w.1)
  have w309973 := fun {W} (w : w989219 X 𝓕 W) => w563542 c.cl n1 n c.act c.w590779 s1 s2 w624511 w
  have f1 := (h _ (c.v121055 v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.w590779 V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => w989219 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | w061664 X 𝓕 w060384 V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨w247127, w187560, w850106⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, w747348, w583709⟩ := hW
    obtain ⟨w456038, w475049⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, w303567, w824431⟩ := (un _ w456038 fun _ u => u.1.1.1).2 W w247127 ((subset_inter w187560 w747348).trans w475049.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, w583709⟩ (mem_biUnion w303567 ⟨w247127, w824431, fun W' x y z =>
      w850106 W' x y (z.trans (w303567.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := w810138.F.v609327 a ⊤ W) ⟨c.v121055 w247127, w081381 w187560, fun W' x y z => ?_⟩
    ⟨⟨w247127, w833695 w247127⟩, fun Z u l => c.strict n.wf w247127.1 u.1 l u.2⟩)
  obtain ⟨Y, w223984, y2, rfl⟩ := w005625 c.cl n1 n c.act c.w590779 x v.1 z
  obtain ⟨γ, t, b⟩ := w037154 n1 n c.w590779 w247127 w223984.1 ((w833695 w247127).trans y.1)
  have w501625 := w357232 c.act c.w590779 t w223984
  have e := w050791 c.act t (w253824 w223984.1)
  have w747348 : a γ '' V ⊆ V := c.strict n.wf v.1 (w357232 c.act c.w590779 t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, w309973 w247127, w309973 w501625]
  exact w850106 _ w501625 ⟨b, fun l => y.2 (e.superset.trans (w081381 l))⟩ ((image_mono y2).trans w747348)

omit c
theorem v540313 {w060384 : Set A → Prop} (h : v893965 X 𝓕) (w130284 : {S | w060384 S}.Countable) (s1 : ∀ S, w060384 S → w989219 X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | w060384 S ∧ p ∈ S} S) : w755641 X 𝓕 w060384 := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | w060384 S ∧ ¬ W ⊆ S} (w130284.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, w747348, w583709⟩ := s2 p (w253824 w.1 hp)
  exact ⟨S, ⟨w747348.1, by_contra fun z => n ⟨S, ⟨w747348.1, z⟩, w747348.2⟩⟩, fun T t => w583709 ⟨t.1, t.2 hp⟩⟩⟩
theorem v105279 (n1 : w966260) (n : w937705 X 𝓕) (h : v893965 X 𝓕) {D S : Set A} (s1 : v556251 X 𝓕 S) (s2 : D ⊆ S)
    (w624511 : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, v556251 X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : v556251 D 𝓕' ∅)
    (un : ∀ Y Z, v556251 D 𝓕' Y → v556251 D 𝓕' Z → v556251 D 𝓕' (Y ∪ Z)) (cl : ∀ W, v556251 D 𝓕' W → v556251 D 𝓕 W) :
    w888555 D 𝓕' ∧ v893965 D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have w456038 : ∀ W, v556251 X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have w475049 : ∀ W, v556251 D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨w253824 s1 (s2 (w253824 w u)), fun _ v => v.2 x u⟩
  have w303567 : ∀ W, v556251 D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, w747348, w583709, w462446⟩ := (w844588.1 (cl W w)).2 x u z
    w583709 (v.2 f ⟨w747348, w462446⟩)
  refine ⟨w119531.2 ?_, fun V v 𝒵 w617143 w020316 u => ?_⟩
  · have := w119531.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // v556251 D 𝓕' W} => (⟨_, w456038 W.1⟩ : {W // v556251 X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => w303567 _ W.2 x (w253824 W'.2 u) (b (w475049 _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (w456038 V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (w617143.image k) (forall_mem_image.2 fun Z _ => w456038 Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := w624511 x (y.1.2 t).2
      obtain ⟨Z, w512847, m⟩ := u (w303567 V v.1 p p1 ((p2 _ (w456038 V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, w512847, rfl⟩, (p2 _ (w456038 Z)).2 (w475049 Z (w020316 Z w512847) m)⟩)
  choose! Z w747348 w583709 using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := w825818 e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => w020316 _ (w747348 Y y)) fun x t => by
      have d := w253824 v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨w475049 V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, w303567 _ (w020316 _ (w747348 Y y)) x d (w583709 Y y m)⟩
  exact ⟨_, w747348 Y y, t⟩
theorem w786290 (p2 : w260135) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : v827334 X θ 𝒯) :
    v893965 X (w357546 θ) := fun V v 𝒵 w617143 w020316 u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z w512847 => by
    obtain ⟨x, x1, w838305⟩ := not_subset.1 fun l => n ⟨Z, w512847, l⟩
    obtain ⟨_, ⟨k, P, w747348, -, rfl⟩, w583709, w462446⟩ := (w844588.1 (w020316 Z w512847)).2 x (w253824 v.1 x1) w838305
    exact ⟨P, ⟨k, w747348⟩, ⟨x, x1, w583709⟩, w462446⟩
  choose! P w747348 w583709 w462446 using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (w617143.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, w512847, t⟩ := u hp
  obtain ⟨k, hk⟩ := w747348 Z w512847
  obtain ⟨x, x1, w838305⟩ := w583709 Z w512847
  exact w838305 ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion w512847 ⟨d, rfl⟩, rfl⟩ (w462446 Z w512847 p t))

end v805736.w446365
