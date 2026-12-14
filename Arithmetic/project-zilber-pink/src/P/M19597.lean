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

theorem w379489 (x : M.F) : w560912.w746031 c.z c.z' (c.w954380.w392085 x) := fun a => c.w560988 (x.step a)

theorem w995140 {x : M.F} (h : w560912.w746031 c.z c.z' x) : c.w954380.w392085 x = x :=
  w560912.ext (funext fun a => c.w926285 (h a))

theorem w230158 {x : M.F} {B : ℝ} (hx : w560912.v804745 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : w560912.w746031 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := w397007 hx (Λ • c.z) s
  rw [w560912.w927538 h₀] at lo hi
  have w938749 : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine w818062 c.w224517 fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem w280952 {x : M.F} {B : ℝ} (hx : w560912.v804745 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.w954380.w392085 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := w995140 c c.w224517.w472739
  rw [← w995140 c (w230158 c hx h₀ hΛ), w739792, w823820, hz]
  rw [w823820, hz, w659468, w659468, c.w693109]

theorem w451309 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 c.z) (d.w392085 c.z'))
    {x : M.F} {B : ℝ≥0} (hx : w560912.v804745 x B) (hip : w530770 (d.w392085 x) (d.w392085 c.z) = w530770 x c.z)
    (hk : w560912.w746031 (d.w392085 c.z) (d.w392085 c.z') (d.w392085 x)) : d.w392085 (c.w954380.w392085 x) = d.w392085 x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := w033369 d hd (w379489 c x)
  have e := congrArg d.w392085 (w280952 c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [w739792 d (by rw [w823820, w659468, w659468, kin.2.1]),
    w739792 d (by rw [w823820, w659468, w659468, hip]), w823820] at e
  exact (hd.smul Λ).v193183 (hd.w305559 kin.1 Λ) (hd.w305559 hk Λ) e

theorem w593536 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 c.z) (d.w392085 c.z')) {x : M.F}
    (hip : w530770 (d.w392085 x) (d.w392085 c.z) ≤ w530770 x c.z)
    (hk : w560912.w746031 (d.w392085 c.z) (d.w392085 c.z') (d.w392085 x)) : d.w392085 (c.w954380.w392085 x) = d.w392085 x := by
  have lim : Tendsto (fun n : ℕ => x.v311397 n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using w560912.w829514 x)
  have e (n : ℕ) : d.w392085 (c.w954380.w392085 (x.v311397 n)) = d.w392085 (x.v311397 n) := by
    have hs := w676567 (n : ℝ≥0) x
    refine w451309 c d hd (w560912.w750666 x n) ?_ ((hs.w954380 d).w990904 hd hk)
    rw [w044525, hs.w693109 d (by rwa [w044525, w044525 c.z]), w044525]
  have l₁ := (((w704508 d).continuous.comp (w704508 c.w954380).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((w704508 d).continuous.tendsto x).comp lim)

theorem w643814 {G : Type} [Group G] (a : w696799 G M) (g : G) (h : a.w392085 g c.z = c.z)
    (h' : a.w392085 g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.w954380.w779923 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.w954380.w779923 ι S) := by
  have w398810 (A : M.Sub Unit) : (a.hom g).app ι (w904492.w264436 fun _ : ι => A) =
      w904492.w264436 fun _ => (a.hom g).app Unit A := by
    rw [w904492.w264436, w904492.w264436, ← v747052.w696799.w200014, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).w884161 _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (w560912.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (w560912.step · m) h'
  show c.w888118 ι _ = a.tow696799.v743860 g ι (c.w888118 ι S)
  simp only [w904492.v174840.w888118, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    v747052.w696799.w200014, w398810, hz, hz']

structure w195637 (b b' : M.F) (k : ℕ) (c : w904492.v174840 M) : Prop where
  z : c.z = w904492.w381057 (k * k) ((k : ℝ≥0) • b)
  w990904 : ∀ x, w560912.w746031 b b' x → w560912.w746031 c.z c.z' x

theorem w362411 {b b' : M.F} (h : w560912.w880964 b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, w195637 b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := w904492.w957648 h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, w560912.w352774], fun x hx a => hk' _ (hx a)⟩

private theorem w169956 {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (w904492.w381057 R y).step a = f ((w904492.w381057 R x).step a) := by
  simp only [w904492.w381057, w560912.w722726, w560912.w664324, h]
  split_ifs <;> simp [ht, hb]

theorem w254744 (d : w322504.w976979 M N) (R : ℕ) (x : M.F) :
    d.w392085 (w904492.w381057 R x) = w904492.w381057 R (d.w392085 x) :=
  w560912.ext (funext fun a => (w169956 _ (d.w572680 Unit) d.w119263 (fun _ => rfl) R a).symm)

namespace w195637
variable {c} {b b' : M.F} {k : ℕ} (hc : w195637 b b' k c) (h : w560912.w880964 b b') (hk : k ≠ 0)
include hc hk

theorem w437487 : w534107 c.z b := fun a => by
  rw [hc.z]
  simp only [w904492.w381057, w560912.w722726, w560912.w664324]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, w560912.w927538 (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem v591684 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.v296260 / k + dist b (b.v311397 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have w305471 : dist ((k : ℝ≥0)⁻¹ • c.z) (b.v311397 k) ≤ √M.v296260 / k := by
    rw [← inv_smul_smul₀ hk' (b.v311397 k), w903466.v039638, hc.z, w904492.w381057, Nat.cast_mul,
      w561841 hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((w560912.w756577 one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.v311397 k) b, dist_comm b (b.v311397 k)]

omit hk in
include h in
theorem w403448 : w560912.w746031 b b' c.z ∧ w560912.w746031 b b' c.z' :=
  w353390 h c.w224517 (hc.w990904 b h.w472739) (hc.w990904 b' h.w190929)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  w557496 h (c.w224517.smul _) (h.w426290 (hc.w403448 h).2 _)
    (c.w224517.w305559 (hc.w990904 b h.w472739) _)

theorem w954380 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 b) (d.w392085 b')) :
    ∃ e, w195637 (d.w392085 b) (d.w392085 b') k e ∧ e.z = d.w392085 c.z ∧ e.z' = d.w392085 c.z' := by
  have w776711 := w033369 d hd (hc.w403448 (w350751 d hd)).2
  obtain ⟨e, he⟩ := w362411 hd hk
  have w337609 : e.z = d.w392085 c.z := by rw [he.z, hc.z, w254744, w823820]
  refine ⟨e, he, w337609, (w740594 e.w224517 ?_ (he.w990904 _ w776711.1)).symm⟩
  rw [w337609]
  exact w049863 d c.w224517 (by rw [w044525, (hc.w437487 hk).w693109 d w776711.2.1.le, w044525])

theorem w593536 (d : w322504.w976979 M N) (hd : w560912.w880964 (d.w392085 b) (d.w392085 b')) {x : M.F}
    (hip : w530770 (d.w392085 x) (d.w392085 b) ≤ w530770 x b) (hx : w560912.w746031 (d.w392085 b) (d.w392085 b') (d.w392085 x)) :
    d.w392085 (c.w954380.w392085 x) = d.w392085 x := by
  obtain ⟨e, he, w337609, w206291⟩ := hc.w954380 hk d hd
  have ho := e.w224517
  have hk' := he.w990904 _ hx
  rw [w337609, w206291] at ho hk'
  exact w000164.w593536 c d ho ((hc.w437487 hk).w693109 d hip).le hk'

omit hk in
include h in
theorem v144756 {G : Type} [Group G] (a : w696799 G M) (g : G) (hb : a.w392085 g b = b)
    (hb' : a.w392085 g b' = b') : a.w392085 g c.z = c.z ∧ a.w392085 g c.z' = c.z' := by
  have w091031 : a.w392085 g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [w696799.w392085, w919229, ← w696799.w392085, hb]
  have hz : a.w392085 g c.z = c.z := by
    rw [hc.z]
    exact w560912.ext (funext fun s => (w169956 _ (v747052.Hom.w922136 _) (v747052.Hom.w696044 _)
      (fun t => (congrArg (w560912.step · t) w091031).symm) _ s).symm)
  have hw := (w391645 (a.hom g) (a.w553964 g Unit)).2 (hc.w403448 h).2
  rw [← w696799.w392085, ← w696799.w392085, ← w696799.w392085, hb, hb'] at hw
  refine ⟨hz, w740594 c.w224517 ?_ (hc.w990904 _ hw)⟩
  rw [← hz]
  exact (w253856 (a.hom g) (a.w553964 g Unit)).2 c.w224517

end w195637

end w357961.w080701.w000164
