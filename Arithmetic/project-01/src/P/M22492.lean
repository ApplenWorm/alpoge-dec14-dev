module
public import P.M46326

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial v160468

namespace w881748

structure w193769 {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.w109972 k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.v668546 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.v668546 (p * 𝒞.k₁ + b)
  w727006 : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.v606273 x →
    aeval x root = algebraMap k S ω → P.w431858 p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.v606273 x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.v080867 x ξ l f (E₀ j)

private theorem w770523 (p : ℕ) {K : Type} [CommRing K] (a : K) : v978183 p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : w192698 k} {𝒜 : v420879 𝒮} (π : 𝒞.w194004 J 𝒜)

private theorem w399878 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (w513829 : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.w076330, aeval z G = 0 := fun G hG => by
  rw [π.w330403] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (w513829 G hG)

private def v478784 {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (w513829 : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.w076330) (aeval z) (w399878 π hz w513829)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.w411791).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (w513829 : ∀ G ∈ J, aeval z G = 0)

private theorem w722375 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    v478784 π z hz w513829 (π.w076330 G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.w411791).symm (π.w076330 G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.w076330) (aeval z) (w399878 π hz w513829)
    ((Ideal.quotientKerAlgEquivOfSurjective π.w411791).symm (π.w076330 G)) = _
  rw [h]
  rfl

private theorem w789742 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    v478784 π z hz w513829 (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.w711992, w722375, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz w513829 in
private theorem w990131 {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (v478784 π z hz w513829) (π.w376142 φ hφ)
  rwa [w722375, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def w783781 (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.w163762 w

private theorem w200182 (w : 𝒮.Base) : π.toBase (w783781 π w) = w :=
  Function.surjInv_eq _ _

private theorem w537307 {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.w990139, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem w486079 {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : w477103 p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := w537307 π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, w770523, mul_zero, add_zero,
    sub_zero]

private theorem w714568 {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : w477103 p 𝒞.I z δ) :
    w221475 p ((v478784 π z hz w513829 : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (w783781 π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.w163762 a
    obtain ⟨H, rfl⟩ := π.w163762 b
    simp only [RingHom.comp_apply, RingHom.coe_coe, w789742]
    rw [w486079 π hz hδ (G := w783781 π _) (G' := G + H)
        (by rw [w200182, map_add]),
      w486079 π hz hδ (w200182 π _), w486079 π hz hδ (w200182 π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.w163762 a
    obtain ⟨H, rfl⟩ := π.w163762 b
    simp only [RingHom.comp_apply, RingHom.coe_coe, w789742]
    rw [w486079 π hz hδ (G := w783781 π _) (G' := G * H)
        (by rw [w200182, map_mul]),
      w486079 π hz hδ (w200182 π _), w486079 π hz hδ (w200182 π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def w578634 (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem w318688 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w578634 z v (G - H) = w578634 z v G - w578634 z v H := by
  simp only [w578634, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem w840889 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w578634 z v (G + H) = w578634 z v G + w578634 z v H := by
  simp only [w578634, map_add, mul_add, Finset.sum_add_distrib]

private theorem w998758 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    w578634 z v (G * H) = aeval z G * w578634 z v H + aeval z H * w578634 z v G := by
  simp only [w578634, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem w123898 (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : w578634 z v (X c) = v c := by
  simp [w578634, pderiv_X, Pi.single_apply]

private def v466447 (v : 𝒞.θ ⊕ 𝒞.η → A) (w573381 : w303889.v864413 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => w578634 z v (w783781 π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → w578634 z v G = w578634 z v G' := fun h =>
      sub_eq_zero.mp (by rw [← w318688]; exact w573381 _ (w537307 π h))
    rw [← w840889]
    exact key (by rw [w200182, map_add, w200182, w200182])

private theorem w475465 (v : 𝒞.θ ⊕ 𝒞.η → A) (w573381 : w303889.v864413 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : v466447 π v w573381 (π.toBase G) = w578634 z v G :=
  sub_eq_zero.mp (by
    rw [show v466447 π v w573381 (π.toBase G) = w578634 z v (w783781 π (π.toBase G)) from rfl,
      ← w318688]
    exact w573381 _ (w537307 π (w200182 π _)))

end Part

private theorem w033355 {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.w878996 root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.w878996 root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : w192698 k} {𝒜 : v420879 𝒮} (π : 𝒞.w194004 J 𝒜)

open Classical in
private def w907483 (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.w261796 d c hc).choose else 0

private theorem w748235 (d : ℕ) (c : 𝒮.Red) :
    (w907483 π d c).IsWeightedHomogeneous 𝒞.v668546 d := by
  unfold w907483
  split_ifs with hc
  · exact (π.w261796 d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem w861940 {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.w076330 (w907483 π d c) = c := by
  unfold w907483
  rw [dif_pos hc]
  exact (π.w261796 d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : w303889 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def w202699 : 𝓗.w109972 k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then w907483 π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.w688782 hφ.choose i = c), w907483 π d₁ (P l hφ.choose e i)
    else 0

private theorem w453972 (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (w202699 π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = w907483 π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [w202699, dif_pos h, hc]

private theorem w764246 (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (w202699 π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.w688782 f i = c), w907483 π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [w202699, dif_pos h, hc]

private theorem w646085 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (w202699 π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [w202699, dif_neg hφ]

private theorem w222243 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (w202699 π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [w202699, dif_neg hφ]

private theorem w746882 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (w202699 π 𝓗 d₀ d₁ P₀ P).v080867 z ξ l φ e = 0 := by
  simp [w303889.w109972.v080867, w646085 π hφ, w222243 π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (w513829 : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem w842210 (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((w202699 π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, v478784 π z hz w513829 (P l f e i) * F (π.w688782 f i) := by
  simp only [w764246, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.w688782 f)
    fun i => v478784 π z hz w513829 (P l f e i) * F (π.w688782 f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← w722375 π hz w513829, w861940 π (hP l f e i)]

include hP₀ hP in
private theorem w815723 (ξ : 𝒞.θ → A) (l : (w202699 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (w202699 π 𝓗 d₀ d₁ P₀ P).v080867 z ξ l (π.index f) e =
      v478784 π z hz w513829 (P₀ l f e) + ∑ i, v478784 π z hz w513829 (P l f e i) * ξ (π.w688782 f i) := by
  simp only [w303889.w109972.v080867]
  rw [w842210 π hz w513829 hP, w453972, ← w722375 π hz w513829,
    w861940 π (hP₀ l f e)]

end Lift

theorem w439195 {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : w192698 k} {𝒜 : v420879 𝒮} {g : ℕ} (𝓗 : w303889 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.w194004 (𝒞.w878996 root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.w552726 = 𝒞.k₁)
    (hcol : w291932 𝒜 (𝓗.w223371 h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.w109972 k, w193769 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨w202699 π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx w432456 => ?_, fun x hx w432456 φ E₀ w713276 ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [w453972]; exact w748235 π _ _
      · rw [w764246]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => w748235 π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [w646085 π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [w222243 π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := w033355 w432456
    have w418967 := w789742 π hx.1 hJx
    have hcov : 𝒜.v665085 (v478784 π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, w550506⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (v478784 π x hx.1 hJx (𝒮.red _))
      rw [w418967, w550506, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have w083319 : ∀ f, aeval x (𝒞.W (π.index f)) = v478784 π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.w295366, w418967]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v w573381 a φ E₀ hu w476996 w808970 l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [w842210 π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (v478784 π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, w418967, aeval_X] using this
      · simp [w222243 π hφ]
    · have w472162 : ∀ G, δ (w783781 π (π.toBase G)) = δ G := fun G =>
        w486079 π hx.1 hδ (w200182 π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have w725101 := hX S _ _ hcov (w714568 π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, w472162] at w725101
          rw [w815723 π hx.1 hJx hP₀ hP, w815723 π hx.1 hJx hP₀ hP, w083319, w083319]
          exact w725101
        · rw [w746882 π hφ, w990131 π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [w746882 π hφ', w990131 π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * v478784 π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.v412643 x E₀ e j ^ p * v478784 π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (v478784 π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, w303889.w223371, Fin.cast_refl, Function.comp_id,
            w418967, w303889.v412643] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * v478784 π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.v412643 x E₀ e j ^ p * v478784 π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (v478784 π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, w303889.w223371, Fin.cast_refl, Function.comp_id,
            w418967, w303889.v412643] using this
        simp only [w815723 π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [w746882 π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, v466447 π v w573381 (a * b) =
            (v478784 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * v466447 π v w573381 b +
              (v478784 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * v466447 π v w573381 a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.w163762 a
          obtain ⟨H, rfl⟩ := π.w163762 b
          rw [← map_mul π.toBase G H, w475465, w475465, w475465, w998758]
          show _ = v478784 π x hx.1 hJx _ * _ + v478784 π x hx.1 hJx _ * _
          rw [w418967, w418967]
        have hunit : IsUnit ((v478784 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.w223371 rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.w223371 rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, w303889.w223371, Fin.cast_refl, Function.comp_id,
            π.w295366, w418967, aeval_X, mul_assoc] using hu
        have HF := hF S _ (v466447 π v w573381) hcov hmul a f E₀ hunit w476996 (fun e' => by
          simpa only [RingHom.coe_coe, w303889.w223371, w418967, w475465, w123898,
            w303889.v137121] using w808970 e') l
        simp only [π.frame_eq, w475465, w123898, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [w842210 π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [w222243 π hφ]
  · have hJx := w033355 (w432456.trans (Algebra.algebraMap_self_apply ω).symm)
    have w418967 := w789742 π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, w550506⟩ := hn α
      have hreg := (π.regular (v478784 π x hx.1 hJx) α (by
        rw [w418967, w550506, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have w619460 := hR k _ f E₀ (ξ ∘ π.w688782 f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.w295366, w418967, w303889.w223371, Fin.cast_refl,
          Function.comp_id] using w713276)
      simp only [w815723 π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at w619460
      exact w619460
    · exact (w713276 (by rw [map_mul, w990131 π hx.1 hJx hφ, zero_mul])).elim

end w881748

end w439130.w611278.w960669
