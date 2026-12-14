import Mathlib
import P.M98769
import P.M30070

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

private structure v479324 (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  w282952 : X →+ X
  w272274 : X →+ X
  PB : Y →+ Y
  w681898 : Y →+ Y
  w516496 : Z →+ Z
  w327128 : Z →+ Z
  w568150 : ∀ a, f (w282952 a) = PB (f a)
  w268104 : ∀ a, f (w272274 a) = w681898 (f a)
  w974970 : ∀ b, g (PB b) = w516496 (g b)
  w045403 : ∀ b, g (w681898 b) = w327128 (g b)
  w271655 : ∀ b, PB (w681898 b) = 0
  w775614 : ∀ b, w681898 (PB b) = 0

namespace v479324

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) : v479324 X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  w282952 := K.w272274
  w272274 := K.w282952
  PB := K.w681898
  w681898 := K.PB
  w516496 := K.w327128
  w327128 := K.w516496
  w568150 := K.w268104
  w268104 := K.w568150
  w974970 := K.w045403
  w045403 := K.w974970
  w271655 := K.w775614
  w775614 := K.w271655

private def w153566 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) : K.w282952.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.w568150, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def w787178 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) : K.PB.ker →+ K.w516496.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.w974970, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def w384863 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) :
    (K.w282952.ker ⧸ K.w272274.range.addSubgroupOf K.w282952.ker) →+
      (K.PB.ker ⧸ K.w681898.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.w153566 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.w268104, ha]; rfl⟩)

private def w785948 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) :
    (K.PB.ker ⧸ K.w681898.range.addSubgroupOf K.PB.ker) →+
      (K.w516496.ker ⧸ K.w327128.range.addSubgroupOf K.w516496.ker) :=
  QuotientAddGroup.map _ _ K.w787178 (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.w045403, ha]; rfl⟩)

private theorem v768555 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (c : K.w516496.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.w974970, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem w542884 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.w272274.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.w268104, h, K.w775614, map_zero]

private theorem w458486 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.w282952.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.w568150, hx, map_sub, map_sub, ha, ha']

private noncomputable def v984444 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (c : K.w516496.ker) :
    K.w272274.ker ⧸ K.w282952.range.addSubgroupOf K.w272274.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.v768555 c)).1,
    K.w542884 _ _ (Classical.choose_spec (K.v768555 c)).2⟩

private theorem w132443 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (c : K.w516496.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.v984444 c = QuotientAddGroup.mk ⟨a, K.w542884 a b ha⟩ := by
  have hs := Classical.choose_spec (K.v768555 c)
  unfold v984444
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.w458486 a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.v768555 c)).1,
      K.w542884 _ _ hs.2⟩ : K.w272274.ker) + ⟨a, K.w542884 a b ha⟩) : X) =
      a - (Classical.choose (K.v768555 c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def w293423 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) :
    K.w516496.ker →+ (K.w272274.ker ⧸ K.w282952.range.addSubgroupOf K.w272274.ker) :=
  AddMonoidHom.mk' K.v984444 (fun c c' => by
    have h1 := Classical.choose_spec (K.v768555 c)
    have h2 := Classical.choose_spec (K.v768555 c')
    rw [K.w132443 (c + c') ((Classical.choose (K.v768555 c)).1 +
      (Classical.choose (K.v768555 c')).1)
      ((Classical.choose (K.v768555 c)).2 + (Classical.choose (K.v768555 c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem w362610 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (c : K.w516496.ker) : K.w293423 c = K.v984444 c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) :
    (K.w516496.ker ⧸ K.w327128.range.addSubgroupOf K.w516496.ker) →+
      (K.w272274.ker ⧸ K.w282952.range.addSubgroupOf K.w272274.ker) :=
  QuotientAddGroup.lift _ K.w293423 (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, w362610,
      K.w132443 c 0 (K.w681898 b') (by rw [K.w045403, hb', hc']) (by rw [map_zero, K.w271655])]
    rfl)


private theorem w663359 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (x : K.w282952.ker) :
    K.w384863 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.w153566 x) := rfl

private theorem w203120 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (x : K.PB.ker) :
    K.w785948 (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.w787178 x) := rfl

private theorem w136161 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) (c : K.w516496.ker) :
    K.delta (QuotientAddGroup.mk c) = K.v984444 c := rfl

private theorem w219849 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) : Function.Exact K.w384863 K.w785948 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [w203120, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have w009678 : K.w327128 c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.w681898 b') = 0 := by rw [map_sub, K.w045403, hb', w009678, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.w282952 a = 0 := K.hf (by
      rw [K.w568150, ha, map_sub, K.w271655, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [w663359, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.w681898 b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [w663359, w203120, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.w327128 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem w808480 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) : Function.Exact K.w785948 K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.v768555 c)
  constructor
  · intro h
    rw [w136161, K.w132443 c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have w158765 : K.w282952 a'' = (Classical.choose (K.v768555 c)).1 := ha''
    have w441061 : (Classical.choose (K.v768555 c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.w568150, w158765, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, w441061⟩, ?_⟩
    rw [w203120]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.v768555 c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [w203120, w136161,
      K.w132443 _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem w095175 {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : v479324 X Y Z) : Function.Exact K.delta K.swap.w384863 := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (w663359 K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.w516496.ker := by
      rw [AddMonoidHom.mem_ker, ← K.w974970, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [w136161, K.w132443 _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.v768555 c)
    rw [w136161, K.w132443 c _ _ hs.1 hs.2]
    refine (w663359 K.swap ⟨(Classical.choose (K.v768555 c)).1,
      K.w542884 _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.v768555 c)).2, hs.2.symm⟩

end v479324

theorem w225474 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (w843171 : AddMonoid.End B) (w666333 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = w843171 (f a)) (w496416 : ∀ b, g (w843171 b) = w666333 (g b))
    (hA : σA ^ n = 1) (hB : w843171 ^ n = 1) (hC : w666333 ^ n = 1) :
    ∃ (f₀ : v019152 σA n →+ v019152 w843171 n) (f₁ : v019152 w843171 n →+ v019152 w666333 n) (f₂ : v019152 w666333 n →+ w881043 σA n)
      (f₃ : w881043 σA n →+ w881043 w843171 n) (f₄ : w881043 w843171 n →+ w881043 w666333 n) (f₅ : w881043 w666333 n →+ v019152 σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (w843171 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg w843171 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((w843171 ^ i) b) = (w666333 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (w496416 _).trans (congrArg w666333 (ih b))
  have w827350 : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, w843171 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, w843171 ^ i) (f x) + (w843171 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, w843171 ^ i) x) =
      (∑ i ∈ Finset.range m, w666333 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, w843171 ^ i) x + (w843171 ^ m) x) =
        (∑ i ∈ Finset.range m, w666333 ^ i) (g x) + (w666333 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : v479324 A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      w282952 := ((1 - σA : AddMonoid.End A) : A →+ A)
      w272274 := (w917488 σA n : A →+ A)
      PB := ((1 - w843171 : AddMonoid.End B) : B →+ B)
      w681898 := (w917488 w843171 n : B →+ B)
      w516496 := ((1 - w666333 : AddMonoid.End C) : C →+ C)
      w327128 := (w917488 w666333 n : C →+ C)
      w568150 := fun a => by
        show f (a - σA a) = f a - w843171 (f a)
        rw [map_sub, hfσ]
      w268104 := fun a => w827350 n a
      w974970 := fun b => by
        show g (b - w843171 b) = g b - w666333 (g b)
        rw [map_sub, w496416]
      w045403 := fun b => hsg n b
      w271655 := fun b => w179303 w843171 n hB ⟨b, rfl⟩
      w775614 := fun b => w391202 w843171 n hB ⟨b, rfl⟩ }
  exact ⟨K.w384863, K.w785948, K.delta, K.swap.w384863, K.swap.w785948, K.swap.delta, K.w219849,
    K.w808480, K.w095175, K.swap.w219849, K.swap.w808480, K.swap.w095175⟩

end w413431

end w507089

end v648205
