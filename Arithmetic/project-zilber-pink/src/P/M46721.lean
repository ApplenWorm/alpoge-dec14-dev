import Mathlib
import P.M94474
import P.M30787
import P.M68850
import P.M94134
import P.M64874

set_option autoImplicit false
noncomputable section
namespace w581521.w704916
open Matrix Filter Topology
open w397618 (w534253 w057085 Is w340002)

theorem w265630 {T : w534253} {D : w063846} {o : w057085 T D} {C : D.v410370} {m : T.w558391} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.w499190 3, o.mat γ = w430843 β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.w499190 γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : w063846} {K : w240050.w151962 D} (μ : w018474 K)
def w918608 (y : w295602 D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : w295602 D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem w918608.add (h : w918608 μ y a z) (h' : w918608 μ y a' z') : w918608 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem w918608.mul (h : w918608 μ y a z) (h' : w918608 μ y a' z') : w918608 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem w918608.const (z : ℂ) : w918608 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem w918608.v665726 : w918608 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ w918608.const hy 0
theorem w918608.v122109 : w918608 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ w918608.const hy 1
theorem w918608.smul (s : ℂ) (h : w918608 μ y a z) : w918608 μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (w918608.const hy s).mul hy h
theorem w918608.v480196 (h : w918608 μ y a z) : w918608 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem w918608.v164908 (h : w918608 μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (w918608.v665726 hy).2)
theorem w918608.v308409 (h : w918608 μ y a z) (hz : z ≠ 0) : w918608 μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : w918608 μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.v164908 hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (w918608.v122109 hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem w918608.v078602 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, w918608 μ y (a i) (z i)) (s : Finset ι) :
    w918608 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using w918608.v665726 hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem w466192 (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, w918608 μ x a z ∧ w918608 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, w918608 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.v480196 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D)
def w320023 (F : T.R) : w295602 D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem w049218 (F G : T.R) (y : w295602 D.n ℝ) : w320023 o (F * G) y = w320023 o F y * w320023 o G y := map_mul _ _ _
theorem w327437 (F G : T.R) (y : w295602 D.n ℝ) : w320023 o (F + G) y = w320023 o F y + w320023 o G y := map_add _ _ _
theorem w528329 (y : w295602 D.n ℝ) : w320023 o 1 y = 1 := map_one _
theorem w933127 {j : ℕ} {F : T.R} (hF : T.v593690 j F) : w320023 o F ∈ D.w414667 := by
  obtain ⟨A, hA, hf⟩ := T.w955998 F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.w357546 M j (w320023 o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [w320023]⟩).1
theorem w771039 (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem w991814 (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (w771039 o x)).1.symm
theorem w712819 (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.v593690 j' F' →
    w320023 o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := w991814 o x
  exact ⟨s, fun {j'} {F'} h => by rw [w320023, e]; exact h s x⟩
theorem w530738 : T.v593690 0 (1 : T.R) := fun s x => by simp
theorem w146489 (j : ℕ) : T.v593690 j (0 : T.R) := fun s x => by simp
theorem w606058 {j j' : ℕ} {F G : T.R} (hF : T.v593690 j F) (hG : T.v593690 j' G) : T.v593690 (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem w558197 {j : ℕ} {F G : T.R} (hF : T.v593690 j F) (hG : T.v593690 j G) : T.v593690 j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem w087499 {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff w340002).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D) {K : w240050.w151962 D} (μ : w018474 K)
def w056211 (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, w320023 o g y ≠ 0 → w918608 μ y b (w320023 o f y / w320023 o g y)
variable {o μ}
theorem w977206 (μ : w018474 K) {j : ℕ} {G : T.R} (hG : T.v593690 j G) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (h : w320023 o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, w320023 o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.w972899 _ (w933127 o hG) _ (w933127 o w530738)
  have ev : ∀ x ∈ D.X, w918608 μ x c (w320023 o G x) := fun x hx => by
    have := hc x hx (by rw [w528329]; exact one_ne_zero)
    exact ⟨this.1, by simpa [w528329] using this.2⟩
  have m := (ev y hy).v308409 hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : w918608 μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).v164908 hy h)] at p
  exact one_ne_zero (p.2.symm.trans (w918608.v122109 hX).2).symm
theorem w608167 {j : ℕ} {G : T.R} (hG : T.v593690 j G) (h : G ≠ 0) : ∃ y ∈ D.X, w320023 o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := w087499 h
  obtain ⟨s, hs⟩ := w712819 o x
  exact ⟨o.pr x, w771039 o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem w907370 {j j' : ℕ} {f g f' g' : T.R} (hg : T.v593690 j g) (hg' : T.v593690 j' g') (w586492 : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : w056211 o μ f g b) (hb' : w056211 o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, w713276⟩ := w608167 (w606058 hg hg') w586492
  refine w466192 hy ?_
  filter_upwards [w977206 μ (w606058 hg hg') hy w713276, self_mem_nhdsWithin] with x hx hX
  rw [w049218] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : w320023 o f' x / w320023 o g' x = w320023 o f x / w320023 o g x := by
    rw [div_eq_div_iff h2 h1, ← w049218, ← w049218, e]
  rwa [v] at this
theorem w016073 {j j' : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 j' g) : ∃ b, w056211 o μ f g b := by
  obtain ⟨b, hb⟩ := μ.w972899 _ (w933127 o hf) _ (w933127 o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D) {K : w240050.w151962 D} (μ : w018474 K)
def w170650 (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.v593690 j f ∧ T.v593690 j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem w357326 {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem w447849 (a : T.F) : ∃ j f g, w170650 a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.w101846 _).1 (RingHom.mem_range_self _ a)
  by_cases w586492 : g = 0
  · refine ⟨0, 0, 1, w146489 0, w530738, one_ne_zero, ?_⟩
    rw [e, w586492]; simp
  · exact ⟨j, f, g, hf, hg, w586492, e⟩
theorem w182643 {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : w170650 a j f g) (r' : w170650 a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (w357326 r.2.2.1) (w357326 r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem w103638 : w170650 (1 : T.F) 0 1 1 := ⟨w530738, w530738, one_ne_zero, by simp⟩
theorem w544390 : w170650 (0 : T.F) 0 0 1 := ⟨w146489 0, w530738, one_ne_zero, by simp⟩
theorem w554616 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : w170650 a j f g) (r' : w170650 a' j' f' g') :
    w170650 (a * a') (j + j') (f * f') (g * g') :=
  ⟨w606058 r.1 r'.1, w606058 r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem w365838 {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : w170650 a j f g) (r' : w170650 a' j' f' g') :
    w170650 (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨w558197 (w606058 r.1 r'.2.1) (add_comm j' j ▸ w606058 r'.1 r.2.1), w606058 r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (w357326 r.2.2.1) (w357326 r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem w924495 {f g f' g' : T.R} {b b' : μ.M} (hb : w056211 o μ f g b) (hb' : w056211 o μ f' g' b') :
    w056211 o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [w049218] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← w049218, ← w049218] at this
theorem w431620 {f g f' g' : T.R} {b b' : μ.M} (hb : w056211 o μ f g b) (hb' : w056211 o μ f' g' b') :
    w056211 o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [w049218] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [w327437, w049218, w049218, w049218]
  convert this using 2 <;> ring
theorem w850050 : w056211 o μ 1 1 1 := fun y hy _ => by rw [w528329, div_one]; exact w918608.v122109 hy
theorem w027767 : w056211 o μ 0 1 0 := fun y hy _ => by
  rw [w528329, div_one, show w320023 o 0 y = 0 from map_zero _]; exact w918608.v665726 hy
variable (o μ)
theorem w457851 (a : T.F) : ∃ b : μ.M, ∀ j f g, w170650 a j f g → w056211 o μ f g b := by
  obtain ⟨j, f, g, r⟩ := w447849 a
  obtain ⟨b, hb⟩ := w016073 (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := w016073 (o := o) (μ := μ) r'.1 r'.2.1
  rwa [w907370 r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (w182643 r r') hb hb']
def w986226 (a : T.F) : μ.M := (w457851 o μ a).choose
theorem w084762 (a : T.F) {j : ℕ} {f g : T.R} (r : w170650 a j f g) : w056211 o μ f g (w986226 o μ a) :=
  (w457851 o μ a).choose_spec j f g r
def w813706 : T.F →+* μ.M where
  toFun := w986226 o μ
  map_one' := w907370 w530738 w530738 (by simp) rfl (w084762 o μ 1 w103638) w850050
  map_zero' := w907370 w530738 w530738 (by simp) rfl (w084762 o μ 0 w544390) w027767
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := w447849 a
    obtain ⟨j', f', g', r'⟩ := w447849 a'
    have r2 := w554616 r r'
    exact w907370 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (w084762 o μ _ r2)
      (w924495 (w084762 o μ a r) (w084762 o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := w447849 a
    obtain ⟨j', f', g', r'⟩ := w447849 a'
    have r2 := w365838 r r'
    exact w907370 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (w084762 o μ _ r2)
      (w431620 (w084762 o μ a r) (w084762 o μ a' r'))
theorem w870839 (a : T.F) {j : ℕ} {f g : T.R} (r : w170650 a j f g) : w056211 o μ f g (w813706 o μ a) :=
  w084762 o μ a r
theorem w104096 {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : w918608 μ (o.pr x) (w813706 o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have w586492 : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : w170650 a j f g := ⟨hf, hg, w586492, eq_div_of_mul_eq (w357326 w586492) e1⟩
  obtain ⟨s, hs⟩ := w712819 o x
  have hgy : w320023 o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := w870839 o μ a r _ (w771039 o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : w534253}
theorem w777043 {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.v593690 (j i) (g i)) :
    T.v593690 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using w530738
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact w606058 (h i) ih
theorem w640995 {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent w340002 z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span w340002 (Set.range F)
  haveI : FiniteDimensional w340002 V := FiniteDimensional.span_of_finite w340002 (Set.finite_range F)
  let b := Module.finBasis w340002 V
  let e : Fin (Module.finrank w340002 V) → T.R := fun k => (b k : T.R)
  have w483531 : Function.Injective e := Subtype.val_injective.comp b.injective
  have w942028 : LinearIndependent w340002 e := b.linearIndependent.map' V.subtype V.ker_subtype
  have w844653 : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff w483531 (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff w483531).2 w942028))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 w844653 (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D) {K : w240050.w151962 D} (μ : w018474 K)
theorem w618166 (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent w340002 z)
    (h0 : ∑ i, z i • w813706 o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => w447849 (a i)
  set G := ∏ i, g i with w281082
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with w517647
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.v593690 (∑ k, j k) G := w777043 _ fun k => (r k).2.1
  have w400965 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have w371417 : ∀ i, w170650 (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ w606058 (r i).1 (w777043 _ fun k => (r k).2.1), hG, w400965, by
      rw [w281082, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (w357326 (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => w016073 (o := o) (μ := μ) (w371417 i).1 w530738
  have hE : ∀ y ∈ D.X, w918608 μ y (∑ i, z i • e i) (∑ i, z i * w320023 o (F i) y) := fun y hy => by
    have := w918608.v078602 hy (fun i => (he i y hy (by rw [w528329]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [w528329] using this
  obtain ⟨w253539, hy0, w713276⟩ := w608167 hG w400965
  have w465394 : ∑ i, z i • e i = 0 := by
    refine ((μ.hom w253539 hy0).2.2.2 _ (hE w253539 hy0).1).2.2.2.2.1 ?_
    filter_upwards [w977206 μ hG hy0 w713276, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := w918608.v078602 hY (fun i => (w870839 o μ (a i) (w371417 i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (w320023 o (F i) y / w320023 o G y) = 0 := q.2.symm.trans (w918608.v665726 hY).2
    have : ∑ i, z i * w320023 o (F i) y = w320023 o G y * ∑ i, z i * (w320023 o (F i) y / w320023 o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have w264725 : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := w712819 o x
    have hX := w771039 o x
    have v := (w918608.v665726 hX).2.symm.trans ((w465394 ▸ hE _ hX).2)
    have e1 : ∑ i, z i * w320023 o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (w371417 i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have w042989 := w640995 z li F w264725
  funext i
  have w085608 : f i = 0 := (mul_eq_zero.1 (w042989 i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [w085608, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D) {K : w240050.w151962 D} (μ : w018474 K)
theorem w394796 (g : T.G) : D.v463352 D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem w181374 (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.w209100 (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.v593690 j f)
    (hG : T.v593690 j G) {b : μ.M} (hb : w056211 o μ f G b) : w056211 o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : w343542 (o.mat g) *ᵥ y ∈ D.X := (P.w425014 (w394796 o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.v593690 j' F → w320023 o (T.ρ g⁻¹ F) y * s.1 ^ j' = w320023 o F (w343542 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : w320023 o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [w320023]; have := T.w231077 g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, w320023]
    change _ = T.ev (o.sec (w933418.v159054 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : w320023 o G (w343542 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem w141830 (g : T.G) (π : T.F →+* T.F) (hπ : w497977 g π) :
    ∃ π', μ.w209100 (o.mat g) π' ∧ ∀ a, w813706 o μ (π a) = π' (w813706 o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.w425014 (w394796 o g))
  have pull : μ.w209100 (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.w936306], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := w447849 a
  have can := o.can.1 g⁻¹
  have r' : w170650 (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [w534253.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine w907370 r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (w870839 o μ _ r') ?_
  intro y hy h
  have hy' : w343542 (o.mat g) *ᵥ y ∈ D.X := (P.w425014 (w394796 o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.v593690 j' F → w320023 o (T.ρ g⁻¹ F) y * s.1 ^ j' = w320023 o F (w343542 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : w320023 o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [w320023]; have := T.w231077 g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, w320023]
    change _ = T.ev (o.sec (w933418.v159054 (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : w320023 o G (w343542 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := w870839 o μ a r _ hy' hG'
  have m : π' (w813706 o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : w063846}
theorem w722293 (γ δ : w473129 D.n) (J : w295602 D.n ℝ) : v089970 (γ * δ) J = v089970 γ (v089970 δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [v089970, Units.val_mul, this, mulVec_mulVec]
theorem w797041 (J : w295602 D.n ℝ) : v089970 (1 : w473129 D.n) J = J := by
  simp [v089970]
def w810083 (D : w063846) : Subgroup (w473129 D.n) where
  carrier := {γ | w323984 D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [w797041]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : v089970 (γ * δ) = v089970 γ ∘ v089970 δ := funext fun J => w722293 γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, v089970 γ⁻¹ (v089970 γ J) = J := fun J => by rw [← w722293, inv_mul_cancel, w797041]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' v202846 D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem w418447 {M : ℕ} : D.w499190 M ≤ w810083 D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem w693526 (v : w295602 D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem w199206 (A B : w427199 D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem w493913 {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : D.Hom D (w933418.w277309 γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, w933418.w277309 γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (w933418.w277309 γ.1 *ᵥ Pi.single i 1) * w933418.w277309 γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [w199206, w693526] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : w295602 D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = w933418.w277309 γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [w933418.w277309, mulVec, dotProduct, Pi.single_apply]
      have w694113 : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, w694113] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have w100606 : ∀ w : w295602 D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, w100606, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, w100606, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (w933418.w277309 γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = v089970 γ y := by
      simp only [v089970]; congr 1 <;> ext i k <;> simp [w933418.w277309]
    rw [e]
    have : v089970 γ y ∈ v089970 γ '' v202846 D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D) {K : w240050.w151962 D} (μ : w018474 K)
theorem w760414 (g : T.G) : ∃ π, μ.w209100 (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.w425014 (w394796 o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.w936306], (hp a).2⟩⟩
theorem w956762 {C : D.v410370} {m : T.w558391} (hm : Is o 1 C 3 m) {γ : w473129 D.n} (hγ : γ ∈ D.w499190 3) :
    ∃ g ∈ m.Γ, o.mat g = w933418.w277309 γ.1 := by
  have ha : γ ∈ w810083 D := w418447 hγ
  have hb : γ⁻¹ ∈ w810083 D := (w810083 D).inv_mem ha
  have hk : w933418.w940399 D D 1 (w933418.w277309 γ.1) := by
    refine ⟨one_pos, w493913 ha, w933418.w277309 γ⁻¹.1, w493913 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [w933418.w277309, w933418.w277309, ← w199206, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [w933418.w277309, w933418.w277309, ← w199206, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [w933418.w277309]
    · simp [w933418.w277309]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.w499190 g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem w932140 {d : ℕ} {f : T.R} (h : T.v593690 d f) (j : ℕ) : T.v593690 (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using w530738
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact w606058 ih h
theorem w984257 {C : D.v410370} {m : T.w558391} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.w209100 (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (w813706 o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (w813706 o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := w771039 o x
  have hfix : ∀ γ ∈ D.w499190 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (v089970 γ x') →
      μ.val (v089970 γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, w841431⟩ := w956762 o hm hγ
    obtain ⟨π, hp⟩ := w760414 o μ g
    have e : w343542 (o.mat g) *ᵥ x' = v089970 γ x' := by
      rw [w841431]; simp only [v089970]; congr 1 <;> ext i k <;> simp [w343542, w933418.w277309]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, w107972⟩ := μ.w676138 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, w369937⟩ := (o.w357546 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, w839725⟩ := (o.w357546 3 j g (by norm_num)).1 hg
  have w855166 : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.w499190 3, o.mat a' = w933418.w277309 γ.1 → T.ρ a' H = H) → H ∈ T.v062926 m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.w499190 g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨w269957, w336326⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.w715738 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have w196225 : c0 ≠ 0 := by
      rintro rfl
      have := m.w872670.2 0 hc0
      simp at this
      exact (ne_of_lt m.w872670.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 w196225
    exact ⟨i, hsupp i hi⟩
  have w512847 : T.v593690 j (m.z w269957 ^ j) := by simpa using w932140 (m.w617143 w269957) j
  have w804382 : m.z w269957 ∈ T.v062926 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨w269957, rfl⟩)
  have w690851 : m.z w269957 ^ j ∈ T.v062926 m.Γ := fun g' hg' => by rw [map_pow, w804382 g' hg']
  have w409123 : T.ev x (m.z w269957 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ w336326
  have w752523 : m.z w269957 ^ j ≠ 0 := fun h => w409123 (by rw [h, map_zero])
  have w574441 : ∀ H, T.v593690 j H → H ∈ T.v062926 m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z w269957 ^ j)) ∧ w170650 b j H (m.z w269957 ^ j) := fun H hH w244673 => by
    obtain ⟨b, hb⟩ := (T.w101846 _).2 ⟨j, H, m.z w269957 ^ j, hH, w512847, rfl⟩
    exact ⟨b, ⟨j, H, w244673, m.z w269957 ^ j, w690851, hH, w512847, w409123, by rw [hb]; exact div_mul_cancel₀ _ (w357326 w752523),
      div_mul_cancel₀ _ w409123⟩, hH, w512847, w752523, hb⟩
  choose w528889 hbF using fun i => w574441 (F i) (hF i).1 (w855166 (hF i).2)
  choose bG hbG using fun i => w574441 (G i) (hG i).1 (w855166 (hG i).2)
  have w092814 : ∀ b, (∃ z, Val m.Γ x b z) →
      w813706 o μ b ∈ Submodule.span ℂ (w813706 o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have w332101 := Submodule.sum_mem (Submodule.span ℂ (w813706 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • w813706 o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (w092814 _ ⟨_, (hbG i).1⟩)
  have w427920 := Submodule.sum_mem (Submodule.span ℂ (w813706 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • w813706 o μ (w528889 i)) fun i _ => Submodule.smul_mem _ _ (w092814 _ ⟨_, (hbF i).1⟩)
  have w133477 : ∀ x' ∈ D.X, w320023 o (m.z w269957 ^ j) x' ≠ 0 →
      w918608 μ x' (∑ i, c' i • w813706 o μ (bG i)) (g x' / w320023 o (m.z w269957 ^ j) x') := fun x' hx' hz => by
    have := w918608.v078602 hx' (fun i => (w870839 o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [w839725 x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / w320023 o (m.z w269957 ^ j) x' =
        ∑ i, c' i * (w320023 o (G i) x' / w320023 o (m.z w269957 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have w422513 : ∀ x' ∈ D.X, w320023 o (m.z w269957 ^ j) x' ≠ 0 →
      w918608 μ x' (∑ i, c i • w813706 o μ (w528889 i)) (f x' / w320023 o (m.z w269957 ^ j) x') := fun x' hx' hz => by
    have := w918608.v078602 hx' (fun i => (w870839 o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [w369937 x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / w320023 o (m.z w269957 ^ j) x' =
        ∑ i, c i * (w320023 o (F i) x' / w320023 o (m.z w269957 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have w328238 : w320023 o (m.z w269957 ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := w712819 o x
    rw [hs w512847]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) w409123
  have e : a * ∑ i, c' i • w813706 o μ (bG i) = ∑ i, c i • w813706 o μ (w528889 i) := by
    refine w466192 hy ?_
    filter_upwards [w977206 μ w512847 hy w328238, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX w913887
    refine ⟨_, w918608.mul hX (⟨w913887, rfl⟩ : w918608 μ x' a (μ.val x' a)) (w133477 x' hX hz), ?_⟩
    convert w422513 x' hX hz using 1
    rw [← w107972 x' hX w913887, mul_div_assoc]
  exact ⟨_, w332101, by rw [(w133477 _ hy w328238).2]; exact div_ne_zero gy w328238, e ▸ w427920⟩
end

section
variable {T : w534253} {D : w063846} (o : w057085 T D) {K : w240050.w151962 D} (μ : w018474 K)
theorem w563096 {γ : w473129 D.n} (ha : γ ∈ w810083 D) : ∃ g, o.mat g = w933418.w277309 γ.1 := by
  have hb : γ⁻¹ ∈ w810083 D := (w810083 D).inv_mem ha
  have hk : w933418.w940399 D D 1 (w933418.w277309 γ.1) := by
    refine ⟨one_pos, w493913 ha, w933418.w277309 γ⁻¹.1, w493913 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [w933418.w277309, w933418.w277309, ← w199206, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [w933418.w277309, w933418.w277309, ← w199206, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [w933418.w277309]
    · simp [w933418.w277309]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem w735985 (q : w340002) : ∃ e : T.F, w170650 e 0 (algebraMap w340002 T.R q) 1 ∧ w813706 o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.v593690 0 (algebraMap w340002 T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.w101846 _).2 ⟨0, algebraMap w340002 T.R q, 1, hq, w530738, rfl⟩
  have r : w170650 e 0 (algebraMap w340002 T.R q) 1 := ⟨hq, w530738, one_ne_zero, he⟩
  refine ⟨e, r, w907370 w530738 w530738 (by simp) rfl (w870839 o μ e r) fun y hy _ => ?_⟩
  rw [w528329, div_one]
  have : w320023 o (algebraMap w340002 T.R q) y = (q : ℂ) := by simp [w320023]
  rw [this]; exact w918608.const hy _
theorem w977765 (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.w499190 N, ∀ x' ∈ D.X, w813706 o μ a ∈ μ.O x' →
    w813706 o μ a ∈ μ.O (v089970 γ x') → μ.val (v089970 γ x') (w813706 o μ a) = μ.val x' (w813706 o μ a) := by
  obtain ⟨j, F, G, r⟩ := w447849 a
  obtain ⟨A1, hA1, h1⟩ := T.w955998 F
  obtain ⟨A2, hA2, h2⟩ := T.w955998 G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' w860464 _ => ?_⟩
  have w023852 : γ ∈ D.w499190 M := by
    unfold w063846.w499190 at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := w563096 o (w418447 hγ)
  have w129223 : g ∈ A1 ⊓ A2 := hM' g γ w023852 hg
  have w774309 : g⁻¹ ∈ A1 ⊓ A2 := inv_mem w129223
  obtain ⟨π', hp⟩ := w760414 o μ g
  have q := w181374 o μ g hp r.1 r.2.1 (w870839 o μ a r)
  rw [h1 _ w774309.1, h2 _ w774309.2] at q
  have fix : π' (w813706 o μ a) = w813706 o μ a :=
    w907370 r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (w870839 o μ a r)
  have e : w343542 (o.mat g) *ᵥ x' = v089970 γ x' := by
    rw [hg]; simp only [v089970]; congr 1 <;> ext i k <;> simp [w343542, w933418.w277309]
  have m1 : π' (w813706 o μ a) ∈ μ.O x' := fix.symm ▸ w860464
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem w509777 {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → w340002),
    LinearIndependent w340002 w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span w340002 (Set.range u)
  haveI : FiniteDimensional w340002 V := FiniteDimensional.span_of_finite w340002 (Set.finite_range u)
  let b := Module.finBasis w340002 V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem w289945 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (w806956 : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, w806956 i k * B i) = P * ∑ i, (∑ k, w806956 i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem w645298 {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.v593690 j (h i)) : T.v593690 j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using w146489 j
  | cons i s m ih => rw [Finset.sum_cons]; exact w558197 (hh i) ih
theorem w101878 {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem w807472 {C : D.v410370} {m : T.w558391} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : w918608 μ (o.pr x) (w813706 o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := w771039 o x
  obtain ⟨N, hN, h3, hfix⟩ := w977765 o μ a
  obtain ⟨j, f, g, hf, hg, gy, w107972⟩ := μ.w676138 N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, w369937⟩ := (o.w357546 N j f hN).1 hf
  obtain ⟨l', c', G, hG, w839725⟩ := (o.w357546 N j g hN).1 hg
  obtain ⟨w269957, w336326⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.w715738 fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have w196225 : c0 ≠ 0 := by
      rintro rfl
      have := m.w872670.2 0 hc0
      simp at this
      exact (ne_of_lt m.w872670.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 w196225
    exact ⟨i, hsupp i hi⟩
  have w512847 : T.v593690 j (m.z w269957 ^ j) := by simpa using w932140 (m.w617143 w269957) j
  have w409123 : T.ev x (m.z w269957 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ w336326
  have w752523 : m.z w269957 ^ j ≠ 0 := fun h => w409123 (by rw [h, map_zero])
  have w574441 : ∀ H, T.v593690 j H → ∃ b : T.F, w170650 b j H (m.z w269957 ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.w101846 _).2 ⟨j, H, m.z w269957 ^ j, hH, w512847, rfl⟩
    exact ⟨b, hH, w512847, w752523, hb⟩
  choose w528889 hbF using fun i => w574441 (F i) (hF i).1
  choose bG hbG using fun i => w574441 (G i) (hG i).1
  have w133477 : ∀ x' ∈ D.X, w320023 o (m.z w269957 ^ j) x' ≠ 0 →
      w918608 μ x' (∑ i, c' i • w813706 o μ (bG i)) (g x' / w320023 o (m.z w269957 ^ j) x') := fun x' hx' hz => by
    have := w918608.v078602 hx' (fun i => (w870839 o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [w839725 x' hx', ← w101878]; exact this
  have w422513 : ∀ x' ∈ D.X, w320023 o (m.z w269957 ^ j) x' ≠ 0 →
      w918608 μ x' (∑ i, c i • w813706 o μ (w528889 i)) (f x' / w320023 o (m.z w269957 ^ j) x') := fun x' hx' hz => by
    have := w918608.v078602 hx' (fun i => (w870839 o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [w369937 x' hx', ← w101878]; exact this
  obtain ⟨s, hs⟩ := w712819 o x
  have w328238 : w320023 o (m.z w269957 ^ j) (o.pr x) ≠ 0 := by
    rw [hs w512847]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) w409123
  have w677318 : w813706 o μ a * ∑ i, c' i • w813706 o μ (bG i) = ∑ i, c i • w813706 o μ (w528889 i) := by
    refine w466192 hy ?_
    filter_upwards [w977206 μ w512847 hy w328238, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX w913887
    refine ⟨_, w918608.mul hX (⟨w913887, rfl⟩ : w918608 μ x' (w813706 o μ a) (μ.val x' (w813706 o μ a))) (w133477 x' hX hz), ?_⟩
    convert w422513 x' hX hz using 1
    rw [← w107972 x' hX w913887, mul_div_assoc]
  obtain ⟨r, w, cf, w087779, hu⟩ := w509777 (Sum.elim c c')
  choose w382967 w682459 using fun q : w340002 => w735985 o μ q
  have w915164 : ∀ k, a * ∑ i, w382967 (cf (Sum.inr i) k) * bG i - ∑ i, w382967 (cf (Sum.inl i) k) * w528889 i = 0 := by
    have := w618166 o μ (Fin r) w (fun k => a * ∑ i, w382967 (cf (Sum.inr i) k) * bG i - ∑ i, w382967 (cf (Sum.inl i) k) * w528889 i)
      w087779 ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (w682459 q).2, mul_sub, Finset.sum_sub_distrib] at w677318 ⊢
      have s1 := w289945 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => w813706 o μ (bG i)) (w813706 o μ a)
      have s2 := w289945 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => w813706 o μ (w528889 i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at w677318
      exact w677318
  have w554665 : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * w320023 o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [w839725 _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * w320023 o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [w320023]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := w554665
  have w685942 : ∀ q : w340002, T.v593690 0 (algebraMap w340002 T.R q) := fun q s x => by simp
  have hg' : T.v593690 j (∑ i, algebraMap w340002 T.R (cf (Sum.inr i) k) * G i) :=
    w645298 _ fun i => zero_add j ▸ w606058 (w685942 _) (hG i).1
  have hf' : T.v593690 j (∑ i, algebraMap w340002 T.R (cf (Sum.inl i) k) * F i) :=
    w645298 _ fun i => zero_add j ▸ w606058 (w685942 _) (hF i).1
  have w745035 : ∀ {ι' : Type} [Fintype ι'] (q : ι' → w340002) (H : ι' → T.R) (y' : w295602 D.n ℝ),
      w320023 o (∑ i, algebraMap w340002 T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * w320023 o (H i) y' := by
    intro ι' _ q H y'; simp [w320023, map_sum, map_mul]
  have HE : ∀ q, T.φ (w382967 q) = T.ι (algebraMap w340002 T.R q) := fun q => by rw [(w682459 q).1.2.2.2, map_one, div_one]
  have w510753 : w170650 (∑ i, w382967 (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap w340002 T.R (cf (Sum.inr i) k) * G i) (m.z w269957 ^ j) :=
    ⟨hg', w512847, w752523, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [w101878]⟩
  have w785338 : w170650 (∑ i, w382967 (cf (Sum.inl i) k) * w528889 i) j (∑ i, algebraMap w340002 T.R (cf (Sum.inl i) k) * F i) (m.z w269957 ^ j) :=
    ⟨hf', w512847, w752523, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [w101878]⟩
  have w930773 := sub_eq_zero.1 (w915164 k)
  have w507285 : T.ev x (∑ i, algebraMap w340002 T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← w745035, hs hg', h0, mul_zero])
  have w986238 := congrArg T.φ w930773
  rw [map_mul, w785338.2.2.2, w510753.2.2.2] at w986238
  have w618857 := w357326 w752523
  have v1 := w870839 o μ _ w510753 _ hy w328238
  have v2 := w870839 o μ _ w785338 _ hy w328238
  rw [← w930773, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs w512847, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using w409123)] at v3
  refine ⟨j, _, fun g' w988809 => ?_, _, fun g' w988809 => ?_, hf', hg', w507285, ?_, v3⟩
  · rw [Subgroup.mem_bot] at w988809; subst w988809; simp
  · rw [Subgroup.mem_bot] at w988809; subst w988809; simp
  · rw [← mul_div_assoc, div_left_inj' w618857] at w986238
    exact w986238
end

theorem w120092
    (co : ∀ {T : w534253} {D : w063846} (o : w057085 T D) (C : D.v410370) (m : T.w558391), Is o 1 C 3 m → ∀ (K : w240050.w151962 D) (μ : w018474 K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : w688233 m n),
        ∃ c : v405338 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.w231743 x → c.w799124 (o.pr x))
    (cm : ∀ {T : w534253} {D : w063846} (o : w057085 T D) (C : D.v410370) (m : T.w558391), Is o 1 C 3 m → ∀ x, D.w296332 (o.pr x) → w851393 x) :
    w510712 := by
  intro T D o C m hm K μ
  exact ⟨w813706 o μ, ⟨fun x a z => ⟨fun h => w104096 o μ h, fun h => w807472 o μ hm h⟩,
    fun ι _ z a li h0 => w618166 o μ ι z a li h0, fun g π hπ => w141830 o μ g π hπ,
    fun x a ha hinv => w984257 o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => w104096 o μ h) n a,
    fun x h => cm o C m hm x h, w265630 hm⟩⟩

theorem w674008 (wz : w234091.w023450) (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) : w510712 :=
  w120092 (fun _ _ _ hm _ _ _ w161593 n a => w736679.co hm w161593 w633122 wz n a)
    (fun _ _ _ hm x h => w987496.v888293 w109143 w059456 w858088 (by norm_num) (by norm_num) hm x h)

end w581521.w704916
