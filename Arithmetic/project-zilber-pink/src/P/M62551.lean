module

public import P.M88747

public import P.M41576

import P.M65132

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466 v767560

variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ : Type}

theorem w521195.v463997 {x : W.M.F} (h : w521195 x) : x.v463997 = 0 := w842465 h

theorem w090610 {x : w142571 v642603} (h : x.v818032) : w521195 (W.F x) := w528268 h

theorem w386961 {Z : w131897 → Γ} (h : Loc Z) : w521195 (w851296 W Z) := w528268 (w437213 h)

theorem w036615.w252960 (B : w036615) : w521195 (B.top W) ∧ w521195 (B.v480196 W) := by
  have hloc := w063112.w977788 B.I
  have w243587 : (w142571.w747705 ⊤ B.I).v818032 := ⟨B.I, w142571.w566887 le_top⟩
  refine ⟨?_, show w521195 (B.g • w457746 _ B.I) from ?_⟩
  · rw [w036615.v385934, w700113 _ hloc]; exact w386961 (Loc.w205776 hloc _)
  · rw [w457746, w515599 _ w243587]
    exact w090610 (w982588.move w243587 B.g.property)


set_option linter.unusedVariables false in
theorem w038301 {x x' : W.M.F} (h : w521195 x) (h' : w521195 x') (h'' : w521195 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, w610132 p → w530770 x p = 0 ∧ w530770 x' p = 0) (a b : ℝ≥0) :
    w521195 (a • x ⊞₂ b • x') := fun p hp => by
  rw [w903466.w044525]
  refine (w736560 ?_ ?_ ?_ a b).le <;> rw [w903466.w044525]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem w732916 {n n' x z : W.M.F} (h : w560912.w880964 n n') (hx : w560912.w746031 n n' x)
    (hz : w560912.w746031 n n' z)
    (t : ℝ≥0) : w530770 z (x ⊞₂ t • n) = w530770 z x + t * w530770 z n := by
  have ht : w560912.w880964 (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← w903466.w658576, show n ⊞₂ n' = 0 from h, w903466.v171606]
  have k : ∀ y, w560912.w746031 n n' y → w560912.w746031 (t • n) (t • n') y := fun y hy => by
    rw [w560912.w880964.w584887 ht, w903466.w659468, w903466.w659468, ← mul_add,
      (w560912.w880964.w584887 h y).1 hy, mul_zero]
  rw [w560912.w880964.w828581 ht (k x hx) (k z hz), w903466.w659468]

theorem w623087.w252960 {Ξ w264715 x y : W.M.F} (w943557 : w560912.w880964 Ξ w264715) (hy : w560912.w746031 Ξ w264715 y) (h : w623087 Ξ x y)
    (hN : w521195 y) (hk : ∀ p : W.M.F, w610132 p → w560912.w746031 Ξ w264715 p ∧ w530770 Ξ p = 0) (t : ℝ≥0) :
    w521195 (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := w299084 Ξ (w903466.box x (t • Ξ)) (w903466.box y (t • Ξ))
  simp only [w493080] at hlim
  have hle := w664046 w943557 (x := w903466.box x (t • Ξ))
    ((w560912.w880964.w867545 w943557) hy ((w560912.w880964.w426290 w943557) (w560912.w880964.w472739 w943557) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (w299084 Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    w903466.w044525 (w903466.box y _), w732916 w943557 hy (hk p hp).1 t, w903466.w044525 p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, w903466.w044525 p y]


variable [W.IsDense]

theorem v777704 {I : Finset v642603} {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : w788341 W I S) :
    w322504.w553964 (M := W.M) (S ⊓ v747052.Sub.pow ι U) = w322504.w553964 S * w322504.w553964 U :=
  w849817 hU hS

theorem w887121 {B : w036615} {x y : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) : w530770 x y = 0 :=
  w446982 B.g⁻¹ x y ▸ w540557 (w521195.g hN _) hx hy

theorem w450247 {I I' : Finset v642603} (hd : Disjoint I I') {x y : W.M.F} (hN : w521195 x)
    (hx : w964890 I x) (hy : w964890 I' y) : w530770 x y = 0 :=
  w540557 hN hx (w964890.v187697 hy hd)

private theorem w628763 {Γ : Type} {Z : w131897 → Γ} {x : W.M.F} (hx : v050344 Z x) {B : w036615}
    (hB : B.w901580 Z) : B.w662836 x := by
  have w329077 := w063112.w351608 hB B.g⁻¹
  rw [w063112.w965917] at w329077
  have w578199 : DependsOn (w205776 B.g⁻¹ Z) ↑B.I := w736670.2 (by
    simpa [w036615.w901580, w036615.v910903, w036615.v114596, v973332.w194015, v973332.w662836] using w329077)
  have hc := w822078 (X := W.M.F) {g | w205776 g (w205776 B.g⁻¹ Z) = w205776 B.g⁻¹ Z}
  have h : w831599 (w205776 B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := v767560.w999090
    (w848504.w014900 hc.1 hc.2) (fun g hg => v050344.smul hx B.g⁻¹ g hg)
  exact (h ▸ w390182 w578199 (B.g⁻¹ • x) : w964890 B.I (B.g⁻¹ • x))

theorem w145035 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) : w530770 x y = 0 :=
  let ⟨_, w408410, w479898⟩ := Indep.w503276 h
  w887121 hN (w628763 hx w408410) (v050344.v187697 hy w479898)

private theorem w819559 {p : W.M.F} (hp : w610132 p) (I : Finset v642603) : w117804 W I p :=
  w964890.v187697 (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem w521195.w520991 {x p : W.M.F} (hN : w521195 x) (hx : w748083 x) (hp : w610132 p) : w530770 x p = 0 :=
  w540557 hN hx.choose_spec (w819559 hp _)

private theorem w170214 {B : w036615} {x x' y y' : W.M.F} (hx : w521195 x) (hxB : B.w662836 x)
    (hx' : x' = x ∨ x' = 0) (hy : w036615.w932892 W B y) (hy' : w036615.w932892 W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : w848504 {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (w903466.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, w305512] using w493080 0 x a b⟩ }
  refine w243425 hcone (w036615.w980889 B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [w126598, w887121 hx hxB hz, mul_zero]

theorem w890365 {B : w036615} {x y y' : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y)
    (hy' : B.w932892 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (w170214 hN hx (Or.inl rfl) hy hy').1
  · simpa only [w305512, w360789] using (w170214 hN hx (Or.inr rfl) hy hy').2.2.symm

theorem w408906 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x)
    (hx : v050344 Z x) (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, w408410, w479898⟩ := Indep.w503276 h
  w890365 hN (w628763 hx w408410) (v050344.v187697 hy w479898) (v050344.v187697 hy' w479898)

theorem w328863 {B : w036615} {x y : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hN' : w521195 y) :
    w521195 (x ⊞₂ y) := fun p hp => by
  have e := (w170214 hN hx (Or.inr rfl) hy (y' := p) <| by
    show w117804 W B.I (B.g⁻¹ • p); rw [hp]; exact w819559 hp _).2.1
  rw [w305512, w087532, zero_add] at e
  exact e ▸ hN' p hp

theorem w280000 {B : w036615} {𝒦 : Set W.M.F} (w209780 : w848504 𝒦) (hN : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.w932892 W y) (hy' : B.w932892 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  w243425 w209780 (w036615.w980889 B).1 (fun u hu _ w573381 => w887121 (hN u hu).1 (hN u hu).2 w573381)
    hx hx' hy hy'

theorem w986775 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : w521195 x)
    (hN' : w521195 x') (w862039 : w521195 (x ⊞₂ x')) (hx : v050344 Z x) (hx' : v050344 Z x') (hy : v050344 Z' y)
    (hy' : v050344 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have w947021 := w717349 x x'
  have w046396 : v050344 Z (x ⊞₂ x') := (w140289 Z).1.box _ hx _ hx'
  refine w243425 ⟨w947021.zero, w947021.smul, w947021.box⟩ (w140289 Z').1 ?_
    ⟨1, 0, by rw [one_smul, w903466.v720974, w903466.w360789]⟩
    ⟨0, 1, by rw [one_smul, w903466.v720974, w903466.w305512]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [w903466.w044525]
  refine w736560 ?_ ?_ ?_ a b <;> rw [w903466.w044525]
  exacts [w145035 h hN hx hu, w145035 h hN' hx' hu, (w145035 h w862039 w046396 hu).le]

theorem w025576 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : w521195 x)
    (hx : v050344 Z x) (hy : v050344 Z' y) : w962033 (x ⊞₂ y) = w962033 y ∧ (w521195 y → w521195 (x ⊞₂ y)) := by
  have hip : ∀ p, w610132 p → w530770 (x ⊞₂ y) p = w530770 y p := fun p hp => by
    have e := (w986775 h hN (fun q _ => (w903466.w468558 q).le)
      (by rwa [w903466.w360789]) hx (w140289 Z).1.zero hy (w610132.v062926 hp Z')).2.1
    rwa [w903466.w305512, w903466.w087532, zero_add] at e
  have hinv := w822078 (X := W.M.F) Set.univ
  exact ⟨w394038 (𝒦 := {p | w610132 p}) (by simpa [w610132] using hinv.1)
    (by simpa [w610132] using hinv.2) hip, fun w328037 p hp => (hip p hp).trans_le (w328037 p hp)⟩

section
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, w131897 → Γ α}
private noncomputable def w140354 (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem w396503 {K : Set X} (hK : w848504 K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → w140354 l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (w396503 hK fun i hi => h i (by simp [hi]))

private theorem w204848 {u : σ → W.M.F} (hu : ∀ α, v050344 (Z α) (u α)) (l : List σ) :
    v050344 (fun ω (β : {β // β ∈ l}) => Z β ω) (w140354 l u) :=
  w396503 (w822078 _).1 fun β hβ =>
    v050344.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem w218950 [Fintype σ] (h : w380137 Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, w821279, dep⟩ := w380137.w731748 h
  have key : Indep (w205776 g (Z a)) (w205776 g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    w188743 (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        w821279 fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [w205776, Function.comp_def, Equiv.Perm.inv_def] using Indep.w205776 key g⁻¹

private theorem w229524 [W.IsDense] [Fintype σ] (h : w380137 Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      w521195 (w140354 l x) ∧ w521195 (w140354 l x') ∧
      dist (w140354 l x) (w140354 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      w530770 (w140354 l x) (w140354 l x') = (l.map fun α => w530770 (x α) (x' α)).sum ∧
      box (w140354 l x) (w140354 l x') = w140354 l (fun α => box (x α) (x' α))
  | [], _ => by simp [w140354, w360789, w521195, w468558]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := w229524 h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := w218950 h (List.nodup_cons.1 hl).1
    have f := w204848 (fun α => (hN α _ (hx α)).2) l
    have f' := w204848 (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨w173738, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := w986775 ind w173738 na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(w025576 ind w173738 ha f).2 n, (w025576 ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [w140354, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem w890687 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} {Z' : w131897 → Δ}
    (h : w380137 Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    w521195 (w381257 Finset.univ x) ∧
    dist (w381257 Finset.univ x ⊞₂ y) (w381257 Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    w530770 (w381257 Finset.univ x ⊞₂ y) (w381257 Finset.univ x' ⊞₂ y') = ∑ α, w530770 (x α) (x' α) + w530770 y y' ∧
    w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := w229524 h w209780 hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → v050344 (fun ω α => Z α ω) (w381257 .univ u) :=
    fun u hu => v050344.mono (w204848 (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (w209780 α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := w986775 h' n n' (b ▸ (w229524 h w209780 hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type}
private theorem w459537 (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • w140354 l u = w140354 l (fun i => c • u i)
  | [] => w903466.v171606 c
  | _ :: l => (w903466.w658576 ..).trans (congrArg _ (w459537 c u l))

private theorem w822729 [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → w140354 l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [w140354, List.map_cons, List.foldr_cons, ← w140354,
      w822729 hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [w360789, w661912 (0 : X), eq_comm]

end

theorem w525773 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z)
    {x : σ → W.M.F} (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := w229524 h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ w224828 a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (w903466.w126598 ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have w046396 (c d : σ → ℝ≥0) : box (w140354 l fun α => c α • x α) (w140354 l fun α => d α • x α) =
      w140354 l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, w224828, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = w140354 l fun α => c α • x α},
    ⟨⟨0, ((w459537 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (w459537 a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ w046396 c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [w046396, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, w903466.w126598, w903466.w659468, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [w822729 (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem w329681 {a a' y : W.M.F} (h : w560912.w880964 a a') (hy : w530770 a y = 0)
    (hy' : w530770 a' y = 0) :
    w560912.w746031 a a' y ∧ w530770 a y = 0 ∧ w530770 a' y = 0 :=
  ⟨(w560912.w880964.w584887 h y).2 (by rw [w903466.w044525 y a, w903466.w044525 y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem w838467 {B : w036615} {a a' y : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ B.w662836 a)
    (ha' : w521195 a' ∧ B.w662836 a') (hy : B.w932892 W y) : w560912.w746031 a a' y ∧ w530770 a y = 0 ∧ w530770 a' y = 0 :=
  w329681 h (w887121 ha.1 ha.2 hy) (w887121 ha'.1 ha'.2 hy)

theorem w112637 {a a' p : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a) (ha' : w521195 a' ∧ w748083 a')
    (hp : w610132 p) : w560912.w746031 a a' p ∧ w530770 a p = 0 ∧ w530770 a' p = 0 :=
  w329681 h (w521195.w520991 ha.1 ha.2 hp) (w521195.w520991 ha'.1 ha'.2 hp)

private theorem w138602 [W.IsDense] {a a' x : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a)
    (ha' : w521195 a' ∧ w748083 a') (hx : w521195 x) (hk : w560912.w746031 a a' x) (c : ℝ≥0) :
    w521195 (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨w374330, hap, -⟩ := w112637 h ha ha' hp
  rw [w903466.w044525, w732916 h hk w374330 c, w903466.w044525 p x, w903466.w044525 p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem w524001 {a a' x : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a)
    (ha' : w521195 a' ∧ w748083 a')
    (hx : w521195 x) (hk : w560912.w746031 a a' x) (c : ℝ≥0) : w521195 (x ⊞₂ c • a) ∧ w521195 (x ⊞₂ c • a') :=
  ⟨w138602 h ha ha' hx hk c, w138602 (w560912.w880964.symm h) ha' ha hx hk.symm c⟩

theorem v387518 {B : w036615} {x w972207 : W.M.F} (hx : w521195 x ∧ B.w662836 x) (hxc : w521195 w972207 ∧ B.w662836 w972207)
    (h : x ⊞₂ w972207 = B.top W) :
    w560912.w880964 x (w972207 ⊞₂ B.v480196 W) ∧ w521195 (w972207 ⊞₂ B.v480196 W) ∧ B.w662836 (w972207 ⊞₂ B.v480196 W) ∧
    ∀ u, B.w662836 u → (w560912.w746031 x (w972207 ⊞₂ B.v480196 W) u ↔ w530770 u (B.top W) ≤ w530770 u x + w530770 u w972207) := by
  have w339905 := (w036615.w224517 (W := W) B).symm
  have w484959 := (w036615.w626181 hxc.2).symm
  have w224517 : w560912.w880964 x (box w972207 (w036615.v480196 W B)) := by
    unfold w560912.w880964
    rw [← w560912.w880964.w184614 w339905 (w036615.w626181 hx.2).symm w484959, h]
    exact w036615.w224517 B
  have w189065 := (w036615.w208856 (W := W) B).2
  refine ⟨w224517, fun p hp => ?_, (w607628 (X := W.M.F) B).1.box _ hxc.2 _ w189065,
    fun u hu => ?_⟩
  · have hoff : w036615.w932892 W B p := v050344.v187697 (w610132.v062926 hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [w044525, w560912.w880964.w828581 w339905 w484959 (w036615.w043260 hoff).symm, w044525 p, w044525 p]
    linarith [w887121 hxc.1 hxc.2 hoff, w887121 (w036615.w252960 B).2 w189065 hoff]
  · have e := (w560912.w880964.w584887 (w036615.w224517 B) u).1 (w036615.w626181 hu)
    have le := w560912.w880964.w572674 w224517 u
    rw [w560912.w880964.w584887 w224517]
    rw [w560912.w880964.w828581 w339905 w484959 (w036615.w626181 hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem w755866 (h : w313321 w142571.v818032 W.F) {x : W.M.F} (hx : x.v463997 = 0) : w521195 x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.v968609 S' ∧ w919496.v560712 S S' < ε := fun S =>
    (by rw [w058570.IsDense.dense]; trivial : S ∈ W.M.w056596 W.v160903 Unit)
  have e : p.w219048.v933416 p.v463997 = p := by
    simp only [w560912.w219048, w560912.w028171, neg_add_cancel, w560912.w352774]
  rw [← e, w560912.w744319, W.w197363 h dense p fun g => hp g, w087532, hx,
    mul_zero, add_zero]


end w357961.w080701
