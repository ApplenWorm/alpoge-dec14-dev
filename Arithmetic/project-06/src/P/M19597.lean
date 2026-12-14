module

public import P.M09226
public import P.M23456

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w000164
open w903466 v767560
variable {K : Type} [Field K] {M N : w322504.{0} K} (c : w904492.v174840 M)

theorem w379489 (x : M.F) : w560912.w746031 c.z c.z' (c.w954380.w392085 x) := fun _ => c.w560988 _
theorem w995140 {x : M.F} (h : w560912.w746031 c.z c.z' x) : c.w954380.w392085 x = x :=
  w560912.ext (funext fun a => c.w926285 (h a))

theorem w230158 {x : M.F} {B : ℝ} (hx : w560912.v804745 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    w560912.w746031 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := w397007 hx (Λ • c.z) s
  rw [w560912.w927538 h₀] at low high
  refine w818062 c.w224517 fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem w280952 {x : M.F} {B : ℝ} (hx : w560912.v804745 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.w954380.w392085 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.w954380.w392085 (Λ • c.z) = Λ • c.z := by rw [c.w954380.w547964, w995140 c c.w224517.w472739]
  rw [← w995140 c (w230158 c hx h₀ hΛ), c.w954380.w939713, fix]
  rw [fix, w659468, w659468, c.w693109]

theorem w451309 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 c.z) (d.w392085 c.z')) {x : M.F} {B : ℝ≥0}
    (hx : w560912.v804745 x B) (hip : w530770 (d.w392085 x) (d.w392085 c.z) = w530770 x c.z)
    (hk : w560912.w746031 (d.w392085 c.z) (d.w392085 c.z') (d.w392085 x)) : d.w392085 (c.w954380.w392085 x) = d.w392085 x := by
  obtain ⟨w403448, w808304, -⟩ := w033369 d hd (w379489 c x)
  have box : ∀ (Λ : ℝ≥0) {y}, w530770 (d.w392085 y) (d.w392085 c.z) = w530770 y c.z →
      d.w392085 (y ⊞₂ Λ • c.z) = d.w392085 y ⊞₂ Λ • d.w392085 c.z := fun Λ y hy => by
    rw [d.w939713, d.w547964]
    rw [d.w547964, w659468, w659468, hy]
  refine (hd.smul (2 * B + 1)).v193183 (hd.w305559 w403448 _) (hd.w305559 hk _) ?_
  rw [← box _ hip, ← box _ w808304, w280952 c hx (by positivity) (by push_cast; linarith)]

theorem w593536 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 c.z) (d.w392085 c.z')) {x : M.F}
    (hip : w530770 (d.w392085 x) (d.w392085 c.z) ≤ w530770 x c.z) (hk : w560912.w746031 (d.w392085 c.z) (d.w392085 c.z') (d.w392085 x)) :
    d.w392085 (c.w954380.w392085 x) = d.w392085 x := by
  have clip : ∀ A : ℝ≥0, d.w392085 (c.w954380.w392085 (x.v311397 A)) = d.w392085 (x.v311397 A) := fun A => by
    refine w451309 c d hd (w560912.w750666 x A) ?_ (((w676567 A x).w954380 d).w990904 hd hk)
    rw [w044525, w044525 (x.v311397 A)]
    exact (w676567 A x).w693109 d (by rwa [w044525, w044525 c.z])
  have lim := w560912.w805022 x
  exact tendsto_nhds_unique ((((d.w178083.continuous.comp c.w954380.w178083.continuous).tendsto x).comp lim).congr clip)
    ((d.w178083.continuous.tendsto x).comp lim)

theorem w643814 {G : Type} [Group G] (a : w696799 G M) (g : G) (h : a.w392085 g c.z = c.z) (h' : a.w392085 g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.w954380.w779923 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.w954380.w779923 ι S) := by
  have sum : ∀ {y : M.F}, a.w392085 g y = y → ∀ t,
      (a.hom g).app ι (w904492.w264436 fun _ => y.step t) = w904492.w264436 fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.tow696799.v743860 g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).w884161 _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.tow696799.v743860 g ι) _).symm
  rw [v747052.w696799.w200014, (a.hom g).w102243, (a.hom g).w107827, (a.hom g).w102243, sum h, sum h, sum h']

structure w195637 (b b' : M.F) (k : ℕ) (c : w904492.v174840 M) : Prop where
  z : c.z = w904492.w381057 (k * k) ((k : ℝ≥0) • b)
  w990904 : ∀ x, w560912.w746031 b b' x → w560912.w746031 c.z c.z' x

theorem w362411 {b b' : M.F} (h : w560912.w880964 b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, w195637 b b' k c := by
  obtain ⟨c, -, hz, w990904⟩ := w904492.w957648 h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, w560912.w352774] at hz
  exact ⟨c, hz, fun x hx a => w990904 _ (hx a)⟩

theorem w254744 (d : w322504.w976979 M N) (R : ℕ) (x : M.F) : d.w392085 (w904492.w381057 R x) = w904492.w381057 R (d.w392085 x) :=
  congrArg (w560912.v189190 1 0 one_pos) (w560912.w444383 _ _ _ R x)

namespace w195637
variable {c} {b b' : M.F} {k : ℕ} (hc : w195637 b b' k c) (h : w560912.w880964 b b') (hk : k ≠ 0)
include hc hk

theorem w437487 : w534107 c.z b := fun a => by
  rw [hc.z, w904492.w381057, w560912.w722726, w560912.w664324, w560912.w927538 (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem v591684 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.v296260 / k + dist b (b.v311397 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.v311397 k) ≤ √M.v296260 / k := by
    have := w560912.w756577 (θ := 0) one_pos ((k : ℝ≥0) • b.v311397 k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.v311397 k)]
    rw [w903466.v039638, hc.z, w904492.w381057, Nat.cast_mul, w561841 hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.v311397 k)]

omit hk in
include h in
theorem w403448 : w560912.w746031 b b' c.z ∧ w560912.w746031 b b' c.z' :=
  w353390 h c.w224517 (hc.w990904 b h.w472739) (hc.w990904 b' h.w190929)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  w557496 h (c.w224517.smul _) (h.w426290 (hc.w403448 h).2 _) (c.w224517.w305559 (hc.w990904 b h.w472739) _)

theorem w954380 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 b) (d.w392085 b')) :
    ∃ e, w195637 (d.w392085 b) (d.w392085 b') k e ∧ e.z = d.w392085 c.z ∧ e.z' = d.w392085 c.z' := by
  obtain ⟨e, he⟩ := w362411 hd hk
  have hz : e.z = d.w392085 c.z := by rw [he.z, hc.z, w254744, d.w547964]
  obtain ⟨w403448, hip, -⟩ := w033369 d hd (hc.w403448 (w350751 d hd)).2
  have w224517 : w560912.w880964 (d.w392085 c.z') (d.w392085 c.z) :=
    w049863 d c.w224517.symm ((hc.w437487 hk).w693109 d hip.le).le
  exact ⟨e, he, hz, (w740594 e.w224517 (hz ▸ w224517.symm) (he.w990904 _ w403448)).symm⟩

theorem w593536 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 b) (d.w392085 b')) {x : M.F}
    (hip : w530770 (d.w392085 x) (d.w392085 b) ≤ w530770 x b) (hx : w560912.w746031 (d.w392085 b) (d.w392085 b') (d.w392085 x)) :
    d.w392085 (c.w954380.w392085 x) = d.w392085 x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.w954380 hk d hd
  exact w000164.w593536 c d (hz ▸ hz' ▸ e.w224517) ((hc.w437487 hk).w693109 d hip).le (hz ▸ hz' ▸ he.w990904 _ hx)

omit hk in
include h in
theorem v144756 {G : Type} [Group G] (a : w696799 G M) (g : G) (hb : a.w392085 g b = b) (hb' : a.w392085 g b' = b') :
    a.w392085 g c.z = c.z ∧ a.w392085 g c.z' = c.z' := by
  have hz : a.w392085 g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (w560912.v189190 1 0 one_pos) ((w612431 _ _ _ _).trans (congrArg _ (w919229 _ _ _ _)))
  have w224517 : w560912.w880964 (a.w392085 g c.z) (a.w392085 g c.z') := (w253856 _ _).2 c.w224517
  have w403448 : w560912.w746031 (a.w392085 g b) (a.w392085 g b') (a.w392085 g c.z') := (w391645 _ _).2 (hc.w403448 h).2
  rw [hz] at w224517
  rw [hb, hb'] at w403448
  exact ⟨hz, w740594 c.w224517 w224517 (hc.w990904 _ w403448)⟩
end w195637

end w357961.w080701.w000164
