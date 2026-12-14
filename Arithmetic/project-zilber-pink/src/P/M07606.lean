import Mathlib
import P.M03519

set_option autoImplicit false
noncomputable section
namespace w581521.w323815
open Matrix w581521.w933418

open IsLocalRing in
theorem w542481 {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (a : V) : a ∈ maximalIdeal V ↔ ‖j a‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have ha : ‖j a‖ ≤ 1 := (hV a).1 a.2
  constructor
  · intro hu
    by_contra hlt
    have h1 : ‖j a‖ = 1 := le_antisymm ha (not_lt.1 hlt)
    have ha0 : (a : ℂ) ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hb : (a : ℂ)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    exact hu (IsUnit.of_mul_eq_one ⟨_, hb⟩ (Subtype.ext (by simp [ha0])))
  · rintro hlt ⟨u, hu⟩
    have hb : ‖j ((u⁻¹ : Vˣ) : V)‖ ≤ 1 := (hV _).1 (u⁻¹ : Vˣ).1.2
    have hm : ((u : V) : ℂ) * ((u⁻¹ : Vˣ) : V) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have := congrArg (fun t => ‖j t‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    rw [hu] at this
    have h0 : 0 ≤ ‖j ((u⁻¹ : Vˣ) : V)‖ := norm_nonneg _
    nlinarith [norm_nonneg (j (a : ℂ))]

open IsLocalRing Polynomial in
theorem w810617 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (z : V) : ∃ (d : ℕ) (a : ℕ → ℕ),
      residue V z ^ d + ∑ i ∈ Finset.range d, (a i : ResidueField V) * residue V z ^ i = 0 := by
  obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (j z) one_pos
  have hz : ‖j z‖ ≤ 1 := (hV z).1 z.2
  have hw1 : ‖(w : ℂ_[p])‖ ≤ 1 := by
    rw [dist_eq_norm] at hw
    have := IsUltrametricDist.norm_add_le_max (j z) ((w : ℂ_[p]) - j z)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le hz hw.le)
  have w056385 : ‖w‖ ≤ 1 := by rwa [← PadicComplex.norm_extends]
  set f := minpoly ℚ_[p] w with w388461
  have hint : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hf : f.Monic := minpoly.monic hint
  have w401429 : spectralValue f = ‖w‖ := PadicAlgCl.spectralNorm_eq p w
  have w639332 : ∀ n, ‖f.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n f.natDegree with h | h | h
    · have h1 := le_ciSup (spectralValueTerms_bddAbove f) n
      rw [spectralValueTerms_of_lt_natDegree f h] at h1
      change _ ≤ spectralValue f at h1
      rw [w401429] at h1
      by_contra hc
      have hpos : (0 : ℝ) < 1 / ((f.natDegree : ℝ) - n) := by
        have : (n : ℝ) < f.natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      have := Real.one_lt_rpow (not_le.1 hc) hpos
      linarith
    · rw [h, hf.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  set ι : ℚ_[p] →+* ℂ := (j.symm : ℂ_[p] →+* ℂ).comp (algebraMap ℚ_[p] ℂ_[p]) with hι
  have w988811 : ∀ c, ‖j (ι c)‖ = ‖c‖ := by
    intro c; simp only [hι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact norm_algebraMap' ℂ_[p] c
  set w' : ℂ := j.symm (w : ℂ_[p]) with hw'
  have w228159 : w' ∈ V := (hV _).2 (by rw [hw', RingEquiv.apply_symm_apply]; exact hw1)
  have hzw : residue V z = residue V ⟨w', w228159⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, w542481 j V hV]
    change ‖j ((z : ℂ) - w')‖ < 1
    rw [map_sub, hw', RingEquiv.apply_symm_apply, ← dist_eq_norm]; exact hw
  have w093242 : ∀ n, ι (f.coeff n) ∈ V := fun n => (hV _).2 (by rw [w988811]; exact w639332 n)
  have w432456 : ∑ i ∈ Finset.range (f.natDegree + 1), ι (f.coeff i) * w' ^ i = 0 := by
    have h0 := minpoly.aeval ℚ_[p] w
    have h1 := congrArg ((j.symm : ℂ_[p] →+* ℂ).comp (algebraMap (PadicAlgCl p) ℂ_[p])) h0
    rw [map_zero, aeval_def, hom_eval₂, eval₂_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have w308564 : ∑ i ∈ Finset.range (f.natDegree + 1), (⟨ι (f.coeff i), w093242 i⟩ : V) * ⟨w', w228159⟩ ^ i = 0 := by
    apply Subtype.ext; simpa using w432456
  have happ : ∀ n, ∃ a : ℕ, residue V ⟨ι (f.coeff n), w093242 n⟩ = (a : ResidueField V) := by
    intro n
    let c' : ℤ_[p] := ⟨f.coeff n, w639332 n⟩
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range c'
    refine ⟨a, ?_⟩
    rw [← map_natCast (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, w542481 j V hV]
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    change ‖j (ι (f.coeff n) - (a : ℂ))‖ < 1
    rw [← map_natCast ι a, ← map_sub, w988811]
    have e : ((c' - a : ℤ_[p]) : ℚ_[p]) = f.coeff n - a := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [PadicInt.norm_def, e] at ha
    exact ha
  choose a ha using happ
  refine ⟨f.natDegree, a, ?_⟩
  have h2 := congrArg (residue V) w308564
  rw [map_zero, map_sum, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← hzw, ha] at h2
  rw [← h2, add_comm]
  congr 1
  have : residue V ⟨ι (f.coeff f.natDegree), w093242 _⟩ = 1 := by
    rw [← map_one (residue V)]; congr 1; apply Subtype.ext; simp [hf.coeff_natDegree]
  rw [← ha, this, one_mul]

open IsLocalRing Polynomial in
theorem w176447 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (x : ResidueField V) : ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, w542481 j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  letI : Algebra (ZMod p) (ResidueField V) := (ZMod.castHom dvd_rfl (ResidueField V)).toAlgebra
  obtain ⟨z, rfl⟩ := residue_surjective x
  obtain ⟨d, a, w437290⟩ := w810617 j V hV z
  have w795580 : degree (∑ i : Fin d, C ((a i : ℕ) : ZMod p) * X ^ (i : ℕ)) < d :=
    degree_sum_fin_lt _
  have hint : IsIntegral (ZMod p) (residue V z) := by
    refine ⟨_, monic_X_pow_add w795580, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← w437290]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_natCast]
  set y := residue V z
  haveI := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {y}) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) {y}) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := IntermediateField.adjoin (ZMod p) {y})
  rw [ZMod.card] at hcard
  refine ⟨Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {y}), Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self (ZMod p) y⟩ :
    IntermediateField.adjoin (ZMod p) {y})
  rw [hcard] at h1
  exact congrArg Subtype.val h1


open IsLocalRing in
theorem w347215 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) : CharP (ResidueField V) p := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, w542481 j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

open Polynomial in
theorem w929728 {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (c : K) (hc : c ^ p = c) :
    ∃ n : ℕ, (n : K) = c := by
  classical
  by_contra w713276
  simp only [not_exists] at w713276
  have : ExpChar K p := ExpChar.prime hp.out
  have hP0 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have w795580 : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
  have hinj : Set.InjOn (fun n : ℕ => (n : K)) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    have h1 := (CharP.natCast_eq_natCast K p).1 hab
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  have hS : insert c ((Finset.range p).image (fun n : ℕ => (n : K))) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      have := map_natCast (frobenius K p) n
      rwa [frobenius_def] at this
  have hcard : (insert c ((Finset.range p).image (fun n : ℕ => (n : K)))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
    exact w713276 n hn
  have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

theorem w442255 {K : Type} [CommRing K] {p e : ℕ} (x : K) (hx : x ^ p ^ e = x) (m : ℕ) :
    x ^ p ^ (e * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem w450464 {K : Type} [CommRing K] {p : ℕ} (hx : ∀ x : K, ∃ e, 0 < e ∧ x ^ p ^ e = x)
    (s : Finset K) : ∃ e, 0 < e ∧ ∀ x ∈ s, x ^ p ^ e = x := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨e, he, hs⟩ := ih
  obtain ⟨f, hf, ha⟩ := hx a
  refine ⟨e * f, Nat.mul_pos he hf, fun x hx' => ?_⟩
  rcases Finset.mem_insert.1 hx' with rfl | hx'
  · rw [mul_comm]; exact w442255 x ha e
  · exact w442255 x (hs x hx') f

def w850023 {A : Type} [CommRing A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => f.comp (w850023 f n)

theorem w769226 {A : Type} [CommRing A] (f : A →+* A) (a b : ℕ) :
    (w850023 f a).comp (w850023 f b) = w850023 f (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (f.comp (w850023 f a)).comp (w850023 f b) = f.comp (w850023 f (a + b))
    rw [RingHom.comp_assoc, ih]

theorem w897583 {A B : Type} [CommRing A] [CommRing B] (f : A →+* A) (f' : B →+* B) (g : A →+* B)
    (h : g.comp f = f'.comp g) (n : ℕ) : g.comp (w850023 f n) = (w850023 f' n).comp g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g.comp (f.comp (w850023 f n)) = (f'.comp (w850023 f' n)).comp g
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, ih, RingHom.comp_assoc]

theorem w363857 {K : Type} [CommRing K] (p : ℕ) [ExpChar K p] (n : ℕ) (x : K) :
    w850023 (frobenius K p) n x = x ^ p ^ n := by
  induction n with
  | zero => simp [w850023]
  | succ n ih =>
    show frobenius K p (w850023 (frobenius K p) n x) = _
    rw [ih, frobenius_def, ← pow_mul, pow_succ]

def w455916 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial ι A :=
  ∏ i ∈ Finset.range n, MvPolynomial.map (w850023 f i) h

theorem w378445 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (a b : ℕ) :
    w455916 f h (a + b) = w455916 f h a * MvPolynomial.map (w850023 f a) (w455916 f h b) := by
  unfold w455916
  rw [Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, w769226]

theorem w308148 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) :
    w455916 f h 1 = h := by
  unfold w455916
  rw [Finset.prod_range_one]
  exact MvPolynomial.map_id h

theorem w048246 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) {k : ℕ}
    (hh : h.IsHomogeneous k) (n : ℕ) : (w455916 f h n).IsHomogeneous (n * k) := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.range n) (fun i => MvPolynomial.map (w850023 f i) h)
    (fun _ => k) (fun i _ => hh.map _)
  simpa [w455916] using this

theorem w061420 {A B : Type} [CommRing A] [CommRing B] {ι : Type} (f : A →+* A) (f' : B →+* B)
    (g : A →+* B) (hc : g.comp f = f'.comp g) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial.map g (w455916 f h n) = w455916 f' (MvPolynomial.map g h) n := by
  unfold w455916
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, MvPolynomial.map_map, w897583 f f' g hc]

theorem w277249 {V : ValuationSubring ℂ} {n : ℕ} (x : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval (fun j => (x j : ℂ)) g = ((MvPolynomial.eval x g : V) : ℂ) := by
  have := MvPolynomial.eval₂_comp_left (algebraMap V ℂ) (RingHom.id V) x g
  rw [RingHom.comp_id] at this
  rw [MvPolynomial.aeval_def]
  exact this.symm

theorem w872207 {V : ValuationSubring ℂ} {n : ℕ} (a : Fin n → ℂ) (ha : ∀ l, a l ∈ V)
    (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval a g = ((MvPolynomial.eval (fun l => (⟨a l, ha l⟩ : V)) g : V) : ℂ) :=
  w277249 (fun l => (⟨a l, ha l⟩ : V)) g

theorem w377863 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin n → A)
    (g : MvPolynomial (Fin n) A) :
    f (MvPolynomial.eval x g) = MvPolynomial.eval (fun l => f (x l)) (MvPolynomial.map f g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left f (RingHom.id A) x g
  rw [RingHom.comp_id] at this
  exact this

theorem w645485 {D : w063846} (c y : w295602 D.n ℝ) (hy : y ∈ D.X) : y ∈ D.v460018 ⊤ c := by
  refine ⟨hy, ?_⟩
  show y - c ∈ Submodule.span ℝ (w729349 '' ((⊤ : w508236 D.n) : Set (w295602 D.n ℚ)))
  rw [pi_eq_sum_univ (y - c)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j
  simp only [w729349]
  split_ifs <;> simp

section w883360
variable {D : w063846} {C : D.v410370} {p : ℕ} {v : v921748 p}
open IsLocalRing

theorem w860839 (g : MvPolynomial (Fin (C.r 3)) v.V) (y : w295602 D.n ℝ) :
    w933418.w265173 v C g y ↔ ∃ i, ∃ hi : w933418.w151962 v C i y, MvPolynomial.eval (fun l => residue v.V ⟨_, hi.2.2.1 l⟩)
      (MvPolynomial.map (residue v.V) g) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, w573381⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      w872207 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff] at w573381
    rw [← w377863 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact w573381
  · rintro ⟨i, hi, w713276⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      w872207 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff]
    rw [← w377863 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not] at w713276
    exact w713276

theorem w995879 (g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V) (y : w295602 D.n ℝ) (h : w933418.w265173 v C (g₁ * g₂) y) :
    w933418.w265173 v C g₁ y ∧ w933418.w265173 v C g₂ y := by
  obtain ⟨i, hi, w713276⟩ := (w860839 _ _).1 h
  rw [map_mul, map_mul] at w713276
  exact ⟨(w860839 _ _).2 ⟨i, hi, left_ne_zero_of_mul w713276⟩, (w860839 _ _).2 ⟨i, hi, right_ne_zero_of_mul w713276⟩⟩

theorem w158014 {g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V}
    (hm : MvPolynomial.map (residue v.V) g₁ = MvPolynomial.map (residue v.V) g₂) (y : w295602 D.n ℝ)
    (h : w933418.w265173 v C g₁ y) : w933418.w265173 v C g₂ y := by
  rw [w860839] at h ⊢
  rw [← hm]
  exact h

theorem w964117 {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) {x : ℂ} (hx : x ∈ v.V) : σ x ∈ v.V := by
  have h1 : σ x - x ^ p ∈ v.V := v.V.mem_of_valuation_le_one _ (hσ x hx).le
  have h2 : x ^ p ∈ v.V := pow_mem hx p
  simpa using add_mem h1 h2

def w940669 {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) : v.V →+* v.V where
  toFun x := ⟨σ x, w964117 hσ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem w008311 {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) (x : v.V) : ((w940669 hσ x : v.V) : ℂ) = σ x := rfl

theorem w605957 {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) (x : v.V) :
    residue v.V (w940669 hσ x) = residue v.V x ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
  have := hσ x x.2
  simpa using this

theorem w191384 {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (g : MvPolynomial (Fin (C.r 3)) v.V) (y : w295602 D.n ℝ) (hy : w933418.w265173 v C g y) :
    ∃ y', w933418.w265173 v C (MvPolynomial.map (w940669 hσ) g) y' := by
  obtain ⟨i, hi, w573381⟩ := hy
  have hex := C.ex 3 σ (by norm_num) (dvd_refl 3) hζ
  obtain ⟨y', u, hM, w376090⟩ := hex.1 y hi.1
  obtain ⟨-, hy', s, hs, hθ⟩ := hex.2 y y' u hM w376090
  have hr : ∀ l, C.θ 3 y' l / C.θ 3 y' i = σ (C.θ 3 y l / C.θ 3 y i) := by
    intro l
    rw [hθ, map_div₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs
  have hunit : ∀ z : v.V, v.V.valuation (z : ℂ) = 1 → v.V.valuation (σ z) = 1 := by
    intro z hz
    have hu : IsUnit z := (v.V.valuation_eq_one_iff z).2 hz
    have := (v.V.valuation_eq_one_iff (w940669 hσ z)).1 (hu.map (w940669 hσ))
    simpa using this
  refine ⟨y', i, ⟨hy', ?_, ?_, ?_⟩, ?_⟩
  · rw [hθ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs ((map_ne_zero σ).2 hi.2.1)
  · intro l; rw [hr]; exact w964117 hσ (hi.2.2.1 l)
  · obtain ⟨T, hT, w857782⟩ := hi.2.2.2
    refine ⟨T, hT, fun l hl => ?_⟩
    rw [hr]; exact hunit ⟨_, hi.2.2.1 l⟩ (w857782 l hl)
  · have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      w872207 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    have e2 : MvPolynomial.aeval (fun l => C.θ 3 y' l / C.θ 3 y' i) (MvPolynomial.map (w940669 hσ) g) =
        ((MvPolynomial.eval (fun l => w940669 hσ (⟨_, hi.2.2.1 l⟩ : v.V))
          (MvPolynomial.map (w940669 hσ) g) : v.V) : ℂ) := by
      have := w277249 (fun l => w940669 hσ (⟨_, hi.2.2.1 l⟩ : v.V)) (MvPolynomial.map (w940669 hσ) g)
      have w990265 : (fun l => C.θ 3 y' l / C.θ 3 y' i) =
          fun l => ((w940669 hσ (⟨_, hi.2.2.1 l⟩ : v.V) : v.V) : ℂ) := funext fun l => hr l
      rw [← this, w990265]
    rw [e2, ← w377863 (w940669 hσ) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, w008311]
    rw [e1] at w573381
    exact hunit _ w573381

theorem w742835 {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) (hζ : σ (C.ζ 3) = C.ζ 3) (n : ℕ) :
    ∀ (g : MvPolynomial (Fin (C.r 3)) v.V) (y : w295602 D.n ℝ), w933418.w265173 v C g y →
      ∃ y', w933418.w265173 v C (MvPolynomial.map (w850023 (w940669 hσ) n) g) y' := by
  induction n with
  | zero =>
    intro g y hy
    refine ⟨y, ?_⟩
    show w933418.w265173 v C (MvPolynomial.map (RingHom.id _) g) y
    rw [MvPolynomial.map_id]; exact hy
  | succ n ih =>
    intro g y hy
    obtain ⟨w223984, h1⟩ := ih g y hy
    obtain ⟨y2, h2⟩ := w191384 hσ hζ _ w223984 h1
    refine ⟨y2, ?_⟩
    rw [MvPolynomial.map_map] at h2
    exact h2

theorem w313173 {r m : ℕ} {c : w295602 D.n ℝ} {σ : ℂ ≃+* ℂ} (hσ : v.w612089 σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (hD : w933418.v527894 v C r m c ⊤) {k : ℕ} (h : MvPolynomial (Fin (C.r 3)) v.V) (hh : h.IsHomogeneous k)
    (y₀ : w295602 D.n ℝ) (hy₀ : w933418.w265173 v C h y₀) (j : ℕ) :
    ∃ y, w933418.w265173 v C (w455916 (w940669 hσ) h (2 ^ j)) y := by
  induction j with
  | zero => exact ⟨y₀, by rw [pow_zero, w308148]; exact hy₀⟩
  | succ j ih =>
    obtain ⟨w223984, h1⟩ := ih
    obtain ⟨y2, h2⟩ := w742835 hσ hζ (2 ^ j) _ w223984 h1
    have hk := w048246 (w940669 hσ) h hh (2 ^ j)
    obtain ⟨w674330, hi1, hu1⟩ := h1
    obtain ⟨w399631, w264240, hu2⟩ := h2
    obtain ⟨-, α, -, -, -, -, h3⟩ := hD (2 ^ j * k) _ _ hk (hk.map (w850023 (w940669 hσ) (2 ^ j)))
      ⟨w223984, w645485 c w223984 hi1.1, ⟨w674330, hi1, hu1⟩⟩ ⟨y2, w645485 c y2 w264240.1, ⟨w399631, w264240, hu2⟩⟩
    rw [pow_succ, mul_two, w378445]
    exact ⟨_, h3⟩

end w883360

open IsLocalRing in
theorem w656415 : w715576 := by
  rintro D C p v r m c σ hC hσ hζ hD k h hh ⟨y₀, hy₀⟩
  classical
  obtain ⟨u, ⟨w618006, j, hj⟩, hu⟩ := hC
  have := w618006
  have hV : ∀ x, x ∈ v.V ↔ ‖j x‖ ≤ 1 := fun x => (hu x).trans (by rw [hj])
  have : CharP (ResidueField v.V) p := w347215 j v.V hV
  have : ExpChar (ResidueField v.V) p := ExpChar.prime w618006.out
  have hcomm : (residue v.V).comp (w940669 hσ) = (frobenius (ResidueField v.V) p).comp (residue v.V) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def]
    exact w605957 hσ x
  have w055743 : MvPolynomial.map (residue v.V) h ≠ 0 := by
    intro h0
    obtain ⟨i, hi, w713276⟩ := (w860839 h y₀).1 hy₀
    rw [h0, map_zero] at w713276
    exact w713276 rfl
  obtain ⟨e, he, w162504⟩ := w450464 (w176447 j v.V hV)
    ((MvPolynomial.map (residue v.V) h).support.image fun d => (MvPolynomial.map (residue v.V) h).coeff d)
  have hfix : MvPolynomial.map (w850023 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) =
      MvPolynomial.map (residue v.V) h := by
    ext d
    rw [MvPolynomial.coeff_map, w363857]
    by_cases hd : (MvPolynomial.map (residue v.V) h).coeff d = 0
    · rw [hd, zero_pow (pow_ne_zero _ w618006.out.ne_zero)]
    · exact w162504 _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hd))
  have hQb : MvPolynomial.map (residue v.V) (w455916 (w940669 hσ) h e) =
      w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e :=
    w061420 _ _ _ hcomm h e
  have w133356 : MvPolynomial.map (frobenius (ResidueField v.V) p)
      (w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
      w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e := by
    have h1 : w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        (∏ i ∈ Finset.range e, MvPolynomial.map (w850023 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h)) *
        MvPolynomial.map (w850023 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) := by
      unfold w455916; exact Finset.prod_range_succ' _ _
    have h2 : w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e *
        MvPolynomial.map (w850023 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) := by
      unfold w455916; exact Finset.prod_range_succ _ _
    have h3 : MvPolynomial.map (frobenius (ResidueField v.V) p)
        (w455916 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
        ∏ i ∈ Finset.range e, MvPolynomial.map (w850023 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h) := by
      unfold w455916
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.map_map]
      rfl
    have h4 : MvPolynomial.map (w850023 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) =
        MvPolynomial.map (residue v.V) h := MvPolynomial.map_id _
    rw [h3]
    rw [h1, h4, hfix] at h2
    exact mul_right_cancel₀ w055743 h2
  have hfp : ∀ d, ∃ n : ℕ, (n : ResidueField v.V) =
      (MvPolynomial.map (residue v.V) (w455916 (w940669 hσ) h e)).coeff d := by
    intro d
    apply w929728
    have := congrArg (fun q => q.coeff d) w133356
    rw [MvPolynomial.coeff_map, frobenius_def] at this
    rw [hQb]
    exact this
  choose nn hnn using hfp
  obtain ⟨h', hh'⟩ : ∃ h' : MvPolynomial (Fin (C.r 3)) ℤ, h' =
      ∑ d ∈ (w455916 (w940669 hσ) h e).support, MvPolynomial.monomial d (nn d : ℤ) := ⟨_, rfl⟩
  have w639332 : ∀ d, h'.coeff d = if d ∈ (w455916 (w940669 hσ) h e).support then (nn d : ℤ) else 0 := by
    intro d
    rw [hh', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have w261472 := w048246 (w940669 hσ) h hh e
  have w053558 : h'.IsHomogeneous (e * k) := by
    intro d hd
    rw [w639332] at hd
    split_ifs at hd with hm
    · exact w261472 (MvPolynomial.mem_support_iff.1 hm)
    · exact absurd rfl hd
  have w418967 : MvPolynomial.map (residue v.V) (h'.map (Int.castRingHom v.V)) =
      MvPolynomial.map (residue v.V) (w455916 (w940669 hσ) h e) := by
    ext d
    simp only [MvPolynomial.coeff_map]
    rw [w639332]
    split_ifs with hd
    · have := hnn d
      rw [MvPolynomial.coeff_map] at this
      rw [← this]
      simp
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  obtain ⟨w223984, hy1⟩ := w313173 hσ hζ hD h hh y₀ hy₀ e
  have hle : e ≤ 2 ^ e := e.lt_two_pow_self.le
  rw [← Nat.add_sub_cancel' hle, w378445] at hy1
  have w146387 := (w995879 _ _ _ hy1).1
  refine ⟨e * k, h', w053558, ⟨w223984, w158014 w418967.symm w223984 w146387⟩, fun y hy => ?_⟩
  have hQ := w158014 w418967 y hy
  rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 he.ne'), w378445, w308148] at hQ
  exact (w995879 _ _ _ hQ).1

end w581521.w323815
