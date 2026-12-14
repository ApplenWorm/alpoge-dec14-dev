import P.M57609

open scoped BigOperators NNReal
noncomputable section
namespace w439130.w873140
open w357961 w357961.v747052 MvPolynomial
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 w207321 w478944 w957165 v834982)
open w357961.w560388.w846893 (v174850 v973332 v129527 w722469 w461399 w181772 w935783 w582451 w807993 v411299 w240864 w084218 w502878 w664217)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem w150651 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : v174850 dep) :
    w935783 p ω a = ∑ l, ω l * w935783 p (w502878 {l}) a := by
  simp only [w935783, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [w502878, Ne.symm hl]) (by simp)]
  simp only [w502878, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem w950833 (a : v174850 dep) : 0 ≤ w935783 p 1 a := by
  simp only [w935783, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem w670856 [Fact p.Prime] {a : v174850 dep} (ha : a ≠ 0) : 0 < w935783 p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [w935783, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem w941808 {K : Type} [CommRing K] {N : ℝ} (φ : v129527 K dep) {g : v129527 K dep}
    (hg : g ∈ w807993 p dep K 1 N) : φ * g ∈ w807993 p dep K 1 N := by
  have hs : IsUpperSet {a : v174850 dep | N ≤ w935783 p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ w935783 p 1 (a + c)
    simp only [w935783, map_add]
    exact (show N ≤ w935783 p 1 a from ha).trans (le_add_of_nonneg_right (w950833 c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem w062616 [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : v129527 K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ w807993 p dep K 1 N) : g ∈ w807993 p dep K 1 N := by
  classical
  rw [w807993, mem_restrictSupport_iff] at h ⊢
  by_contra w713276
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 w713276
  obtain ⟨c, hc, w159613⟩ := (g.support.filter fun a => w935783 p 1 a < N).exists_min_image (w935783 p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, w133564⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 w133564)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have w081924 : w935783 p 1 (x + y) = w935783 p 1 x + w935783 p 1 y := map_add (Finsupp.weight _) x y
      have hlt : w935783 p 1 y < w935783 p 1 c := by
        rw [← hxy]
        change w935783 p 1 y < w935783 p 1 (x + y)
        linarith [w670856 (p := p) hx]
      exact absurd (w159613 y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans w133564⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem w816770 (ω : ι → ℝ) (t : v973332 dep → ℕ) :
    w404436 p ω t = ∑ l, ω l * ∑ β ∈ v834982 dep {l}, w614340 p t β := by
  simp only [w404436, v834982, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : v973332 dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem w759969 {a : v174850 dep} {t : v973332 dep → ℕ}
    (h : ∀ l, w935783 p (w502878 {l}) a = ∑ β ∈ v834982 dep {l}, w614340 p t β) (ω : ι → ℝ) :
    w935783 p ω a = w404436 p ω t := by
  rw [w150651, w816770]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem w843908 (T : Finset ι) (t : v973332 dep → ℕ) :
    w404436 p (w502878 T) t = ∑ β ∈ v834982 dep T, w614340 p t β := by
  simp [w404436, v834982, w502878, Finset.sum_filter]
end Degrees

section w507421
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : w404550 p dep} {h : ℕ}

private def w173951 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W) (v : Z.N.tov747052.W) :
    v129527 (w646443 p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.tov747052.w775052 => f (g.1 v)) (by simp) ρ.π)

private theorem w058274 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W)
    (v : Z.N.tov747052.W) (a : v174850 dep) : (w173951 ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem w415249 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W)
    (v w : Z.N.tov747052.W) :
    w173951 ρ f (v + w) = w173951 ρ f v + w173951 ρ f w := by
  ext a
  simp [w058274]

private theorem w493580 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W) (c : w646443 p)
    (v : Z.N.tov747052.W) : w173951 ρ f (c • v) = C c * w173951 ρ f v := by
  ext a
  simp [w058274, coeff_C_mul]

private theorem w577848 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W)
    (v : Z.N.tov747052.W) {N : ℝ} (hN : N ≤ h) (β : v973332 dep) :
    w173951 ρ f ((Z.ϱ (X β)).1 v) - X β * w173951 ρ f v ∈ w807993 p dep (w646443 p) 1 N := by
  classical
  rw [w807993, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.tov747052.w775052 => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, w058274, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, w058274]

private theorem w859701 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W) {N : ℝ}
    (hN : N ≤ h) (φ : v129527 (w646443 p) dep) :
    ∀ v, w173951 ρ f ((Z.ϱ φ).1 v) - φ * w173951 ρ f v ∈ w807993 p dep (w646443 p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (w646443 p) Z.N.tov747052.w775052 c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (w646443 p) Z.N.tov747052.w775052 c).1 v = c • v from rfl, w493580,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, w415249]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (w941808 φ (w577848 ρ f v hN β))
      using 1
    ring

private theorem w724769 {π : ∀ N : ℝ, v129527 (w646443 p) dep →ₗ[w646443 p] w461399 p dep (w646443 p) N}
    {E : (ι → ℤ) → v129527 (w646443 p) dep} (hd : v411299 p dep (w646443 p) π E) (ρ : Z.w507421 h)
    (f : Module.Dual (w646443 p) Z.N.tov747052.W) {N : ℝ} (hN : N ≤ h) (w291740 : N ≤ p) (φ : v129527 (w646443 p) dep)
    (v : Z.N.tov747052.W) : π N (w173951 ρ f ((Z.ϱ φ).1 v)) = π N (φ * w173951 ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N w291740]
  exact w859701 ρ f hN φ v

private theorem w602300 (ρ : Z.w507421 h) (f : Module.Dual (w646443 p) Z.N.tov747052.W)
    {s : Set (v973332 dep → ℕ)} {x : Unit → Z.N.tov747052.W} (hx : x ∈ (Z.G.v121055 s).1) {Q : Set (v174850 dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, w935783 p ω a = w404436 p ω t) → a ∈ Q) :
    w173951 ρ f (x ()) ∈ restrictSupport (w646443 p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra w468052
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.v780494 s = 0 := by
    simp only [w357961.w560388.w779380.w420888.v780494, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra w713276
      exact w468052 (hQ a t ht (w759969 (ρ.degree a t w713276)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [w058274]
  change f ((ρ.π a).1 ((Z.G.v780494 s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem w335706 {π : ∀ N : ℝ, v129527 (w646443 p) dep →ₗ[w646443 p] w461399 p dep (w646443 p) N}
    {E : (ι → ℤ) → v129527 (w646443 p) dep} (hd : v411299 p dep (w646443 p) π E) (ρ : Z.w507421 h)
    (f : Module.Dual (w646443 p) Z.N.tov747052.W) {N : ℝ} (w291740 : N ≤ p) {x : Unit → Z.N.tov747052.W}
    (hx : x ∈ (Z.G.v121055 {t | N ≤ w404436 p 1 t}).1) : π N (w173951 ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N w291740]
  exact w602300 ρ f hx fun a t ht hat => by
    change N ≤ w935783 p 1 a
    rw [hat 1]
    exact ht
end w507421

section w731238
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, v129527 (w646443 p) dep →ₗ[w646443 p] w461399 p dep (w646443 p) N} {E : (ι → ℤ) → v129527 (w646443 p) dep}

private theorem w709932 (hd : v411299 p dep (w646443 p) π E) {N : ℝ} (w291740 : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : v129527 (w646443 p) dep} (hg : g ∈ w582451 p dep (w646443 p) (w502878 T) θ)
    {F : v129527 (w646443 p) dep}
    (hF : F ∈ w722469 p dep (w646443 p) N) (w164261 : F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      w181772 p dep (w646443 p) N (w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 T) θ) := by
    rw [← hd.w905348 N w291740 z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (w646443 p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ w164261

private theorem w197140 (hd : v411299 p dep (w646443 p) π E) {N : ℝ} (w291740 : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : v129527 (w646443 p) dep} (hg : g ∈ w807993 p dep (w646443 p) τ γ)
    {F : v129527 (w646443 p) dep}
    (hF : F ∈ w722469 p dep (w646443 p) N) (w074585 : F ∈ w240864 p dep (w646443 p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ w181772 p dep (w646443 p) N (w240864 p dep (w646443 p) τ γ) := by
    rw [← hd.w278090 N w291740 τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ w074585

omit [Fintype ι] in
private theorem w344028 (N N' : ℝ) (K : w689164 (w667447 ι (ι → ℤ))) :
    w451021 p dep N N' K ≤ w240864 p dep (w646443 p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : w322504.{0} (w646443 p)} {κ : ℝ} {X : w207321 p Ω (w957165 dep) κ} {P : w478944} {η : ℝ}
  {w065886 : w128386 X P η E} {h : ℕ}

private theorem w829802 (hd : v411299 p dep (w646443 p) π E) (ρ : w065886.w507421 h)
    (f : Module.Dual (w646443 p) w065886.N.tov747052.W) {e : ℝ} (w807147 : (1 - e) * P.N ≤ h) (w291740 : (1 - e) * P.N ≤ p)
    (hO : w065886.L.lift (X.v129527 P) ≤ w065886.G.v121055 {t | (1 - e) * P.N ≤ w404436 p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → w065886.L.lift (w185648 X P (.c ω γ)) ≤
      w065886.G.v121055 {t | (γ - e) * P.N ≤ w404436 p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ w404436 p 1 t})
    (hT : ∀ T : Finset ι, ((v834982 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : w689164 (w667447 ι (ι → ℤ))) :
    K.v783589 v732368 → ∀ x ∈ (K.eval w065886.v452872).1, ∀ F (hF : F ∈ w722469 p dep (w646443 p) ((1 - e) * P.N)),
      F ∈ w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e)) →
        π _ (w173951 ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF w379302
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((w065886.G.v121055 {t | ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤
        θ * P.N}).v945542 (w065886.ϱ (E z))).1 ⊔ (w065886.L.lift (X.v129527 P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have w232266 : F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 T) ((θ + e) * P.N) ⊓
        w240864 p dep (w646443 p) 1 ((1 - e) * P.N) := w379302
      have w164261 := (Submodule.mem_inf.1 w232266).1
      change π _ (w173951 ρ f ((w065886.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [w415249, map_add, LinearMap.add_apply, w335706 hd ρ f w291740 (hO ho),
        LinearMap.zero_apply, add_zero, w724769 hd ρ f w807147 w291740]
      refine w709932 hd w291740 z T _ ?_ hF w164261
      refine w602300 ρ f hw fun a t ht hat => ?_
      change w935783 p (w502878 T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, w843908]
      have w706548 := hT T
      rw [mul_sub] at w706548
      rw [add_mul]
      linarith
    | c ω γ =>
      have w232266 : F ∈ w240864 p dep (w646443 p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        w240864 p dep (w646443 p) 1 ((1 - e) * P.N) := w379302
      have w577641 := (Submodule.mem_inf.1 w232266).1
      have hg := w602300 ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        w935783 p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ w935783 p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ w935783 p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ w935783 p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have w568271 : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ w291740]
        exact hg'
      rw [← hgg, map_add, w568271, add_zero]
      exact w197140 hd w291740 _ (fun l => (ω l).2) _ hg hF w577641
  | sup x y ihx ihy =>
    intro hK v w573381 F hF w379302
    have hv' : v ∈ (x.eval w065886.v452872).1 ⊔ (y.eval w065886.v452872).1 := w573381
    have w232266 : F ∈ w451021 p dep P.N ((1 - e) * P.N) (x.map (w124723 e)) ⊓
      w451021 p dep P.N ((1 - e) * P.N) (y.map (w124723 e)) := w379302
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (w173951 ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [w415249, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 w232266).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 w232266).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v w573381 F hF w379302
    have hv' : v ∈ (x.eval w065886.v452872).1 ⊓ (y.eval w065886.v452872).1 := w573381
    have w232266 : F ∈ w451021 p dep P.N ((1 - e) * P.N) (x.map (w124723 e)) ⊔
      w451021 p dep P.N ((1 - e) * P.N) (y.map (w124723 e)) := w379302
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 w232266
    have h₁ := w344028 _ _ _ hF₁
    have h₂ := w344028 _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : w722469 p dep (w646443 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end w731238

theorem w133101 : w371672 := by
  intro scale w278090 p _ ι _ _ dep n a e σ S ρ z K U hK w629422 hU hUK c hc
  obtain ⟨h80, w376869, h2, w777271, -, -, w850987, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, w469651⟩ := w278090 p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := v394629 (Fintype.card (v973332 dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.w938749
  have w872332 : (1 : ℝ) ≤ Fintype.card (v973332 dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have w595136 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le w595136
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have w291740 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have w807147 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((v834982 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((v834982 dep T).card : ℝ) ≤ Fintype.card (v973332 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have w647932 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard w647932, (v834982 dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.w432579]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.v860310]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (w646443 p)]
  intro f
  have key : w173951 ρ f (x ()) ∈ w807993 p dep (w646443 p) 1 ((1 - e) * P.N) := by
    refine w062616 (hd.w265309 z) ?_
    rw [← hd.ker _ w291740, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e)) ⊔
      (w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 Finset.univ) (2 * e * P.N) ⊓
        w240864 p dep (w646443 p) 1 ((1 - e) * P.N)) := w629422 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := w344028 _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : w722469 p dep (w646443 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : w173951 ρ f (x ()) ∈ w582451 p dep (w646443 p) (w502878 Finset.univ) (2 * e * P.N) :=
      w602300 ρ f (hU hx) fun a t ht hat => by
        change w935783 p (w502878 Finset.univ) a ≤ 2 * e * P.N
        have h1 : w502878 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [w502878]
        rw [hat, h1]
        exact ht
    rw [w709932 hd w291740 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← w724769 hd ρ f w807147 w291740]
    exact w829802 hd ρ f w807147 w291740 hO w469651 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra w713276
  exact not_le.2 hc (((mem_restrictSupport_iff (w646443 p)).1 key)
    (mem_support_iff.2 (by rwa [w058274])))

end w439130.w873140
