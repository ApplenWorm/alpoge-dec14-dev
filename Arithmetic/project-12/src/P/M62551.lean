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
theorem w386961 {Z : w131897 → Γ} (h : Loc Z) : w521195 (w851296 W Z) := w090610 (w437213 h)
theorem w036615.w252960 (B : w036615) : w521195 (B.top W) ∧ w521195 (B.v480196 W) := by
  refine ⟨w090610 ?_, (w090610 ⟨B.I, w142571.w566887 le_top⟩).g B.g⟩
  rw [w036615.v910903, ← w142571.w838187]
  exact w142571.v818032.move ⟨B.I, w142571.w861120 le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem w038301 {x x' : W.M.F} (h : w521195 x) (h' : w521195 x') (h'' : w521195 (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, w610132 p → w530770 x p = 0 ∧ w530770 x' p = 0) (a b : ℝ≥0) : w521195 (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [w044525] at this ⊢
  exact (w736560 ((w044525 _ _).trans (h0 p hp).1) ((w044525 _ _).trans (h0 p hp).2) this a b).le

private theorem w047611 {a a' x : W.M.F} (h : w560912.w880964 a a') (hx : w560912.w746031 a a' x) : w478944 a a' x :=
  (h.w584887 x).1 hx
private theorem w373864 {a a' x p : W.M.F} (h : w560912.w880964 a a') (hx : w478944 a a' x) (hp : w478944 a a' p) (c : ℝ≥0) :
    w530770 (x ⊞₂ c • a) p = w530770 x p + c * w530770 a p := by
  rw [w044525, w478944.w828581 (w586972 h c) (hx.v391426 c) (hp.v391426 c), w659468, w044525 p, w044525 p]
theorem w623087.w252960 {Ξ w264715 x y : W.M.F} (w943557 : w560912.w880964 Ξ w264715) (hy : w560912.w746031 Ξ w264715 y) (h : w623087 Ξ x y) (hN : w521195 y)
    (hk : ∀ p : W.M.F, w610132 p → w560912.w746031 Ξ w264715 p ∧ w530770 Ξ p = 0) (t : ℝ≥0) : w521195 (x ⊞₂ t • Ξ) := fun p hp => by
  have w978985 := w047611 w943557 hy
  have w403448 : w560912.w746031 Ξ w264715 (y ⊞₂ t • Ξ) := (w943557.w584887 _).2 (w478944.box w943557 w978985 ((w216329 w943557).smul t))
  have w305471 : w831518 Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (w299084 Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (w299084 Ξ _ _) ?_
    simpa only [w493080, Function.comp_def] using lim
  have := w664046 (x := x ⊞₂ t • Ξ) w943557 w403448 (hk p hp).1
  rw [w305471, zero_mul, add_zero, w373864 w943557 w978985 (w047611 w943557 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem v777704 {I : Finset v642603} {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : w788341 W I S) :
    w322504.w553964 (M := W.M) (S ⊓ v747052.Sub.pow ι U) = w322504.w553964 S * w322504.w553964 U := w849817 hU hS
theorem w887121 {B : w036615} {x y : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) : w530770 x y = 0 := by
  rw [← w446982 B.g⁻¹, w540557 (hN.g _) hx hy]
theorem w450247 {I I' : Finset v642603} (hd : Disjoint I I') {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x)
    (hy : w964890 I' y) : w530770 x y = 0 := w540557 hN hx (hy.v187697 hd)
theorem w145035 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) : w530770 x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.w503276
  w887121 hN (hx.on hB) (hy.v187697 hB')
omit [W.IsDense] in
private theorem w610132.w658189 {p : W.M.F} (hp : w610132 p) : w964890 ∅ p := fun g _ _ _ => hp g
private theorem w610132.v187697 {p : W.M.F} (hp : w610132 p) (B : w036615) : B.w932892 W p := by
  rw [w036615.w932892, hp]
  exact hp.w658189.v187697 (Finset.disjoint_empty_right _)
theorem w521195.w520991 {x p : W.M.F} (hN : w521195 x) (hx : w748083 x) (hp : w610132 p) : w530770 x p = 0 :=
  let ⟨I, hI⟩ := hx
  w450247 (Finset.disjoint_empty_right I) hN hI hp.w658189
omit [W.IsDense] in
private theorem w438976 (x : W.M.F) : w848504 (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, w903466.v720974 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (w224828 a b x).symm⟩
private theorem w375557 {B : w036615} {x y y' : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hy' : B.w932892 W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    w530770 (a • x ⊞₂ y) (b • x ⊞₂ y') = w530770 (a • x) (b • x) + w530770 y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  w243425 (w438976 x) B.w980889.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [w126598, w887121 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem w725068 {B : w036615} {x y u : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hu : B.w932892 W u) :
    w530770 (x ⊞₂ y) u = w530770 y u := by simpa using (w375557 hN hx hy hu 1 0).2.1
theorem w890365 {B : w036615} {x y y' : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hy' : B.w932892 W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (w375557 hN hx hy hy' 1 1).1),
    by simpa using (w375557 hN hx hy hy' 1 0).2.2.symm⟩
theorem w408906 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.w503276
  w890365 hN (hx.on hB) (hy.v187697 hB') (hy'.v187697 hB')
theorem w328863 {B : w036615} {x y : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hN' : w521195 y) :
    w521195 (x ⊞₂ y) := fun p hp => (w725068 hN hx hy (hp.v187697 B)).trans_le (hN' p hp)
theorem w025576 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) : w962033 (x ⊞₂ y) = w962033 y ∧ (w521195 y → w521195 (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.w503276
  ⟨w394038 w070370.1 w070370.2 fun _ hp => w725068 hN (hx.on hB) (hy.v187697 hB') (w610132.v187697 hp B),
    w328863 hN (hx.on hB) (hy.v187697 hB')⟩
theorem w280000 {B : w036615} {𝒦 : Set W.M.F} (w209780 : w848504 𝒦) (hN : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.w932892 W y) (hy' : B.w932892 W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  w243425 w209780 B.w980889.1 (fun x hx _ hy => w887121 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem w986775 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : w521195 x) (hN' : w521195 x')
    (w862039 : w521195 (x ⊞₂ x')) (hx : v050344 Z x) (hx' : v050344 Z x') (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.w503276
  have flat := w717349 x x'
  refine w280000 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.v187697 hB')
    (hy'.v187697 hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨w038301 hN hN' w862039 (fun p hp => ⟨hN.w520991 (hx.w590214 h.1) hp, hN'.w520991 (hx'.w590214 h.1) hp⟩) a b,
    (w607628 B).1.box _ ((w607628 B).1.smul a _ (hx.on hB)) _ ((w607628 B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem w749154 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) :
    ∃ B : σ → w036615, ∀ α, (∀ x : W.M.F, v050344 (Z α) x → (B α).w662836 x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, v050344 (Z β) x → ∃ J, Disjoint (B α).I J ∧ w964890 J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.w731748
  have on : ∀ α (x : W.M.F), v050344 (Z α) x → w964890 (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).w658189 (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def w473946 {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem w331611 {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • w473946 l u = w473946 l fun α => c • u α := by
  induction l with
  | nil => exact w903466.v171606 c
  | cons a l ih => exact (w658576 c (u a) (w473946 l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem w231101 {σ : Type} {𝒦 : Set W.M.F} (h : w848504 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : w473946 l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem w148982 {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → w473946 l u = u a) ∧ (a ∉ l → w473946 l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : w473946 (b :: l) u = u b ⊞₂ w473946 l u := rfl
    rcases eq_or_ne b a with rfl | w713276
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, w360789], by simp⟩
    · simpa [e, hu b w713276, w713276.symm] using ih hl

private theorem w229524 {σ : Type} {B : σ → w036615} {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ (B α).w662836 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).w932892 W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    w521195 (w473946 l x) ∧ dist (w473946 l x) (w473946 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      w530770 (w473946 l x) (w473946 l x') = (l.map fun α => w530770 (x α) (x' α)).sum ∧
      w473946 l x ⊞₂ w473946 l x' = w473946 l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (w468558 p).le, by simp [w473946], w468558 _, w360789 _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have w433116 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).w932892 W (w473946 l u) := fun u hu =>
      w231101 (B a).w980889.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := w280000 (w209780 a) (hN a) (hx a) (hx' a) (w433116 x hx) (w433116 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨w328863 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (w433116 x hx) i₁, p₁, p₂, p₃⟩

private theorem v306323 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z)
    {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    w521195 (w381257 Finset.univ x) ∧ dist (w381257 Finset.univ x) (w381257 Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      w530770 (w381257 Finset.univ x) (w381257 Finset.univ x') = ∑ α, w530770 (x α) (x' α) ∧
      w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := w749154 (W := W) h
  simp only [← Finset.sum_map_toList]
  exact w229524 w209780 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, w513829⟩ := (hB α).2 β hβ y (hN β y hy).2; w513829.v187697 hd) hx hx'
    (Finset.nodup_toList _)

private theorem w437023 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z)
    {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) :
    w848504 {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = w381257 Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • w381257 Finset.univ x = w381257 Finset.univ fun α => c • x α :=
    fun c x => w331611 _ x c
  refine ⟨⟨fun _ => 0, fun α => (w209780 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (w209780 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (w209780 α).box _ (hx α) _ (hx' α), (v306323 h w209780 hN hx hx').2.2.2⟩

theorem w890687 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} {Z' : w131897 → Δ} (h : w380137 Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    w521195 (w381257 Finset.univ x) ∧
    dist (w381257 Finset.univ x ⊞₂ y) (w381257 Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    w530770 (w381257 Finset.univ x ⊞₂ y) (w381257 Finset.univ x' ⊞₂ y') = ∑ α, w530770 (x α) (x' α) + w530770 y y' ∧
    w381257 Finset.univ x ⊞₂ w381257 Finset.univ x' = w381257 Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.w503276
  obtain ⟨i₁, i₂, i₃, i₄⟩ := v306323 h w209780 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = w381257 Finset.univ x}, w521195 z ∧ B.w662836 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(v306323 h w209780 hN hu hu).1, (w607628 B).1.w381257 fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := w280000 (w437023 h w209780 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.v187697 hB') (hy'.v187697 hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem w525773 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) {x : σ → W.M.F}
    (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, w521195 y ∧ v050344 (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (w140289 (Z α)).1.smul c _ (hx α).2⟩
  have w617739 := fun α => w438976 (x α)
  have cone := w437023 h w617739 hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, w573381, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(v306323 h w617739 hN hu w573381).2.2.2, (v306323 h w617739 hN hw fun α => (w617739 α).box _ (hu α) _ (w573381 α)).2.2.1,
      (v306323 h w617739 hN hw hu).2.2.1, (v306323 h w617739 hN hw w573381).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := w573381 α
    rw [← ha, ← hb, w224828, w659468, w659468, w659468, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (w617739 β).zero]
    · exact (((w148982 (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (v306323 h w617739 hN hu hu).1
theorem w838467 {B : w036615} {a a' y : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ B.w662836 a) (ha' : w521195 a' ∧ B.w662836 a')
    (hy : B.w932892 W y) : w560912.w746031 a a' y ∧ w530770 a y = 0 ∧ w530770 a' y = 0 := by
  have e := w887121 ha.1 ha.2 hy
  have e' := w887121 ha'.1 ha'.2 hy
  exact ⟨(h.w584887 y).2 (by rw [w044525 y, w044525 y, e, e', add_zero]), e, e'⟩
theorem w112637 {a a' p : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a) (ha' : w521195 a' ∧ w748083 a')
    (hp : w610132 p) : w560912.w746031 a a' p ∧ w530770 a p = 0 ∧ w530770 a' p = 0 := by
  have e := ha.1.w520991 ha.2 hp
  have e' := ha'.1.w520991 ha'.2 hp
  exact ⟨(h.w584887 p).2 (by rw [w044525 p, w044525 p, e, e', add_zero]), e, e'⟩
theorem w524001 {a a' x : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a) (ha' : w521195 a' ∧ w748083 a')
    (hx : w521195 x) (hk : w560912.w746031 a a' x) (c : ℝ≥0) : w521195 (x ⊞₂ c • a) ∧ w521195 (x ⊞₂ c • a') := by
  have h' : w560912.w880964 a' a := (w661912 a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := w112637 h ha ha' hp
  · rw [w373864 h (w047611 h hk) (w047611 h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [w373864 h' (w047611 h hk).symm (w047611 h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem v387518 {B : w036615} {x w972207 : W.M.F} (hx : w521195 x ∧ B.w662836 x) (hxc : w521195 w972207 ∧ B.w662836 w972207) (h : x ⊞₂ w972207 = B.top W) :
    w560912.w880964 x (w972207 ⊞₂ B.v480196 W) ∧ w521195 (w972207 ⊞₂ B.v480196 W) ∧ B.w662836 (w972207 ⊞₂ B.v480196 W) ∧
    ∀ u, B.w662836 u → (w560912.w746031 x (w972207 ⊞₂ B.v480196 W) u ↔ w530770 u (B.top W) ≤ w530770 u x + w530770 u w972207) := by
  have w224517 : B.v480196 W ⊞₂ B.top W = 0 := (w661912 _ _).trans B.w224517
  have par : ∀ u : W.M.F, B.w662836 u → w478944 (B.v480196 W) (B.top W) u := fun u hu =>
    (w047611 B.w224517 (w036615.w626181 hu)).symm
  have w066619 : w560912.w880964 x (w972207 ⊞₂ B.v480196 W) := by
    rw [w560912.w880964, ← w478944.v084743 w224517 (par x hx.2) (par w972207 hxc.2), h]
    exact B.w224517
  refine ⟨w066619, ?_, (w607628 B).1.box _ hxc.2 _ B.w208856.2, fun u hu => ?_⟩
  · simpa using (w524001 B.w224517 ⟨B.w252960.1, B.w208856.1.w590214⟩ ⟨B.w252960.2, B.w208856.2.w590214⟩ hxc.1
      (w036615.w626181 hxc.2) 1).2
  · have h₁ := w828581 u x w972207
    have h₂ : w530770 u (B.v480196 W) + w530770 u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [w066619.w584887, w478944.w828581 w224517 (par w972207 hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem w755866 (h : w313321 w142571.v818032 W.F) {x : W.M.F} (hx : x.v463997 = 0) : w521195 x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.w056596 W.v160903 Unit := fun S =>
    w058570.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.w219048.v933416 p.v463997 := by rw [w560912.w219048, w560912.w028171, neg_add_cancel, w560912.w352774]
  rw [e, W.w197363 h dense p hp, w560912.w744319, hx, w087532, mul_zero, add_zero]

end w357961.w080701
