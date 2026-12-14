module

public import P.M56929

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w855494
open w903466 v767560 Module
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w237055 {d d' : ℕ} (h : d ≤ d') : w691908 p d ≤ w691908 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem w139535 {d : ℕ} {v : v954643 p} : v ∈ w691908 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem w200376 {i d : ℕ} (h : i < d) : e p i ∈ w691908 p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem w961784 (v : v954643 p) : ∀ᶠ d in atTop, v ∈ w691908 p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => w139535.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance w648885 (d : ℕ) : Module.Finite (ZMod p) (w691908 p d) := by
  rw [w691908, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem w603535 {d : ℕ} {w053045 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d) {φ : w042895 p} {v : v954643 p}
    (w573381 : v ∈ w053045) (hφ : φ v ≠ 0) : w053045 ⊔ LinearMap.ker φ ⊓ w691908 p d = w691908 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ w053045 := w053045.smul_mem _ w573381
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def w521941 (w053045 w815867 : Submodule (ZMod p) (v954643 p)) : ℝ :=
  (finrank (ZMod p) w053045 + finrank (ZMod p) w815867 - 2 * finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p))) *
    Real.log p

abbrev w457586 (j d : ℕ) (u : W.M.F) : Prop := v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) u
theorem w457586.mono {d d' : ℕ} {u : W.M.F} (h : w457586 j d u) (hd : d ≤ d') : w457586 j d' u :=
  v050344.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem w457586.box {d : ℕ} {u u' : W.M.F} (h : w457586 j d u) (h' : w457586 j d u') : w457586 j d (u ⊞₂ u') :=
  (w140289 _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem w981815 (d : ℕ) : Indep (w864189 (v663444 d : w617383 p j)) (w886509 (w490805 (p ^ (j + 1)) w509575 d)) := by
  refine w188743 (I := {v558972 (p ^ (j + 1)) (w509575 d)}) (I' := w490805 (p ^ (j + 1)) w509575 d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [w864189, v663444, w037283, v724479]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (w509575.injective (congrArg Prod.snd e))
theorem w140190 (d : ℕ) : w135277 (v663444 d : w617383 p j) ≠ 0 := fun e =>
  (w791363 (p := p) (n := j) 1).1 isUnit_one (by simpa [w135277] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d₀ d : ℕ}
include h hG
theorem w375686 (hB : w053045 ≤ w691908 p d) : w457586 j d (w332852 G w053045 d) := (w386418 h hG hB).2.1
private theorem w009443 (d : ℕ) : w521195 (G.up (j + 1) (w864189 (v663444 d))) ∧ v050344 (w864189 (v663444 d : w617383 p j)) (G.up (j + 1) (w864189 (v663444 d))) :=
  have w228972 := (hG.w649889 h j.le_succ).1
  ⟨w228972.w252960 _ (w501424 (w140190 d)), w228972.eqv.v062926 (w501424 (w140190 d))⟩

theorem w441741 (hB : w053045 ≤ w691908 p d₀) {u : W.M.F} (hu : w457586 j d₀ u) (hd : d₀ ≤ d) :
    w530770 (w332852 G w053045 d) u = w530770 (w332852 G w053045 d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (w237055 hd)
    have hN := w009443 h hG d
    have := (w986775 (w981815 d) hN.1 (x' := 0) (fun q _ => (w468558 q).le) (by simpa using hN.1) hN.2
      (w140289 _).1.zero (w375686 h hG hB') (hu.mono hd)).2.1
    rw [w394180 h hG hB', w661912, ← ih]
    simpa using this

theorem w261232 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) {u u' : W.M.F} (hu : w457586 j d₀ u) (hu' : w457586 j d₀ u')
    (e : w332852 G w053045 d₀ ⊞₂ u = w332852 G w815867 d₀ ⊞₂ u') (hd : d₀ ≤ d) : w332852 G w053045 d ⊞₂ u = w332852 G w815867 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := w009443 h hG d
    have step : ∀ {w053045 : Submodule (ZMod p) (v954643 p)} {u : W.M.F}, w053045 ≤ w691908 p d₀ → w457586 j d₀ u →
        w332852 G w053045 (d + 1) ⊞₂ u = G.up (j + 1) (w864189 (v663444 d)) ⊞₂ (w332852 G w053045 d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (w237055 hd)
      rw [w394180 h hG hB, (w408906 (w981815 d) hN.1 hN.2 (w375686 h hG hB) (hu.mono hd)).2,
        w661912 (w332852 G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem w279778 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) : dist (w332852 G w053045 d) (w332852 G w815867 d) = √(w521941 w053045 w815867) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := w332852 G w053045 d)), v758105, ← w206583, ← w206583, (w945061 h hG hB hB).1,
    (w945061 h hG hB' hB').1, (w945061 h hG hB hB').1, inf_idem, inf_idem, w521941]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem w800538 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) : 0 ≤ w521941 w053045 w815867 := by
  have : Module.Finite (ZMod p) w053045 := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) w815867 := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p)) : ℝ) ≤ finrank (ZMod p) w053045 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p)) : ℝ) ≤ finrank (ZMod p) w815867 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem w110241 (hB : w053045 ≤ w691908 p d₀) (hd : d₀ ≤ d) : w530770 (w071100 G d) (w332852 G w053045 d₀) = d₀ * (j * v489123 η) := by
  rw [← w710765 h hG, w441741 h hG bot_le (w375686 h hG hB) hd, (w945061 h hG bot_le hB).1]
  simp
theorem w522977 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w071100 G d) (w332852 G w053045 d₀ ⊞₂ w332852 G w815867 d₀) = w530770 (w071100 G d) (w332852 G w053045 d₀) + w530770 (w071100 G d) (w332852 G w815867 d₀) := by
  rw [w110241 h hG hB hd, w110241 h hG hB' hd, ← w710765 h hG,
    w441741 h hG bot_le ((w375686 h hG hB).box (w375686 h hG hB')) hd, w710765 h hG, w184241 h hG hB hB',
    w110241 h hG hB le_rfl, w110241 h hG hB' le_rfl]
theorem w161295 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) (hd : d₀ ≤ d) :
    w332852 G w053045 d ⊞₂ w332852 G w815867 d₀ = w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w071100 G d ∧
    w530770 (w071100 G d) (w332852 G w053045 d ⊞₂ w332852 G w815867 d₀) = w530770 (w071100 G d) (w332852 G w053045 d) + w530770 (w071100 G d) (w332852 G w815867 d₀) := by
  have hS := sup_le hB hB'
  have e : w332852 G w053045 d ⊞₂ w332852 G w815867 d₀ = w071100 G d ⊞₂ w332852 G (w053045 ⊔ w815867) d₀ := by
    rw [← w710765 h hG]
    exact w261232 h hG hB bot_le (w375686 h hG hB') (w375686 h hG hS)
      (by rw [(w945061 h hG hB hB').2, w231040, w661912]) hd
  have self : ∀ x w : W.M.F, w530770 x (x ⊞₂ w) = w530770 x x + w530770 x w := fun x w => by
    rw [w530770, w809199, w909958, w206583]; ring
  refine ⟨e.trans (w661912 _ _), ?_⟩
  rw [e, self, w110241 h hG hS hd, w110241 h hG hB' hd, w110241 h hG (hB.trans (w237055 hd)) le_rfl]
  nth_rw 2 [← w710765 h hG]
  rw [w110241 h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem w492106 (d : ℕ) : w666990.w231743 (1 : w234091 p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem w222377 (d₀ : ℕ) : w100423 D η l (1 : w234091 p j) d₀ ⊞₂ w385731 G d₀ = 0 :=
  (w661912 _ _).trans (w521168 h hG (w492106 d₀)).1
theorem w053063 (hB : w053045 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w560912.w746031 (w385731 G d₀) (w100423 D η l (1 : w234091 p j) d₀) (w332852 G w053045 d) := (w521168 h hG (w492106 d₀)).2.2.2.1 w053045 d hB hd
theorem w864496 (hB : w053045 ≤ w691908 p d₀) (hd : d₀ ≤ d) : w903466.w478944 (w100423 D η l (1 : w234091 p j) d₀) (w385731 G d₀) (w332852 G w053045 d) :=
  w903466.w478944.symm (((w521168 h hG (w492106 d₀)).1.w584887 _).1 (w053063 h hG hB hd))
theorem w131631 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w332852 G w053045 d) (w332852 G w815867 d₀ ⊞₂ w100423 D η l (1 : w234091 p j) d₀) =
      w530770 (w332852 G w053045 d) (w332852 G w815867 d₀) + w530770 (w332852 G w053045 d) (w100423 D η l (1 : w234091 p j) d₀) :=
  w903466.w478944.w828581 (w222377 h hG d₀) (w864496 h hG hB' le_rfl) (w864496 h hG hB hd)
theorem w217303 (hB : w053045 ≤ w815867) (hB' : w815867 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w332852 G w053045 d) (w332852 G w815867 d₀ ⊞₂ w100423 D η l (1 : w234091 p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := w864496 h hG hA hd
  rw [w385731, w441741 h hG hA (w375686 h hG le_rfl) hd, (w945061 h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [w131631 h hG hA hB' hd, w441741 h hG hA (w375686 h hG hB') hd, (w945061 h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end w357961.w080701.w855494
