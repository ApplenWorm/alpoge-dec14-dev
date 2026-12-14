import P.M78153
import P.M81192
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.w442963
open Matrix MvPowerSeries w380013 w380013.w559729 w380013.w442963
open W.w249835 (mono w579332 v918387 v665726)

theorem v584265 (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, w630828 B (M i j)) → (∀ i j, w630828 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, w630828 (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x w971503 a b c i => ?_⟩
  obtain ⟨L, l1, w079641⟩ := h B M M' w971503 a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := v918387 (j := none) (w579332 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((w079641 _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine w831427 ⟨_, v0, v2 none, (c v).1 ((w079641 v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have w575353 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left w971503 (mul_nonneg w575353 w575353)]

section
variable {A : Type} [CommRing A]
theorem w970620 (D : w927134 A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [w098465]
    exact add_mem (w657277 ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem w685232 {κ : Type} [Fintype κ] (c : κ → A) (d : κ → w927134 A) : ∃ D : w927134 A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem w562159 {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ w165267 σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := v998217 (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : w681938) {d : ℕ}
def w253276 (W : w295602 s.s.N (w413510 d ℂ)) (a : w295602 s.s.N ℂ) (c : Fin d → w413510 d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * v592540 j (W i) ∈ w165267 (Fin d) ℂ ^ 3
theorem w623906 : w161820 s.H s.μ ℂ := (w268486 s).map (algebraMap ℚ ℂ)
variable {s} {Λ : w476069.v574918 s.l} {q : w427199 s.s.N ℂ} {W Z : w295602 s.s.N (w413510 d ℂ)} {a b : w295602 s.s.N ℂ} {c : Fin d → w413510 d ℂ}
theorem w478423 {A B : Type} [CommRing A] [CommRing B] {u : w295602 s.s.N A} {v : w295602 s.s.N B} (h : w135607 s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : w135607 s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem w255619 {A : Type} [CommRing A] {u : w295602 s.s.N A} (h : w135607 s.H s.μ Λ u) : w135607 s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem w784017 (hq : Lie.v298013 s.H.L q) (hW : w135607 s.H s.μ ⊤ W) (w512847 : w135607 s.H s.μ ⊤ Z)
    (f : w925180 s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : w253276 s W a c ↔ w253276 s Z (q *ᵥ a) c := by
  have G : w161820 s.H s.μ (w413510 d ℂ) := (w623906 s).map C
  have w971215 : w135607 s.H s.μ ⊤ (-Z) := w478423 w512847 fun i => neg_eq_zero.2
  have w827369 : w135607 s.H s.μ ⊤ (-W) := w478423 hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have w075445 : w231902 s.H ⊤ k := hk ▸ w939312 (w939312 (G.w107602 w971215) (w179757 (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.w107602 hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (v592540 j ∘ W)) i = v592540 j (Z i) := fun j i w => by
    have l1 : w135607 s.H s.μ ⊤ (v592540 j ∘ (-Z)) := w478423 w971215 fun i e => (congrArg (v592540 j) e).trans (map_zero _)
    have e : k.map (v592540 j) = ad s.H.L _ (k *ᵥ (v592540 j ∘ W) + v592540 j ∘ (-Z)) * k := by
      rw [L.w512220, add_mul, ← w075445.1.2, hk, w759003, w759003, w066027 G _ w971215 l1, w066027 G _ hW (w478423 hW fun i e =>
        (congrArg (v592540 j) e).trans (map_zero _)), show (q.map C).map (v592540 j) = 0 from Matrix.ext fun _ _ => w277546 j _,
        (G.w107602 w971215).1.2, G.w018129 w971215 l1]
      noncomm_ring
    have := G.w743629 (w801746.1 (w304167 f (w433939 w075445).isRegular (e ▸ show w925180 s.H s.μ (k.map (v592540 j)) from fun a b h => (congrArg (v592540 j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (v592540 j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : w427199 _ (w413510 d ℂ)} {v}, w925180 s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ w165267 (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ w165267 (Fin d) ℂ ^ 3 := fun f h i w => w430380 _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (v592540 j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * v592540 j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * v592540 j (Z i) := fun i w => by
    have := G.w881410 w827369
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, w045393]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (v165967 f (w433939 w075445)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (w433939 w075445), one_mulVec, h3] at this

section
variable (hd : v231836 s Λ = d) (w512847 : w135607 s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd w512847 inj

theorem w395834 {v : w295602 s.s.N (w413510 d ℂ)} (h : w135607 s.H s.μ Λ v) : ∃ c : Fin d → w413510 d ℂ, ∀ i, v i = ∑ j, c j * v592540 j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (w512847 i y)
  have u : IsUnit (of fun a j => v592540 j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => v592540 j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => v592540 j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => v592540 j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem w018069 (w752523 : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ w165267 (Fin d) ℂ ^ 3) {Y : w295602 s.s.N ℂ}
    (hY : w135607 s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : w161820 s.H s.μ (w413510 d ℂ) := (w623906 s).map C
  have w369714 : w135607 s.H s.μ Λ (C ∘ Y : w295602 _ (w413510 d ℂ)) := w478423 hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := w395834 hd w512847 inj (v := -(C ∘ Y)) (w478423 w369714 fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := w685232 c v592540
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : w295602 _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (w742129 D (ex s.H (-Z)) (C ∘ b)) i
    rwa [w066027 G D (Z := -Z) (w478423 w512847 fun i => neg_eq_zero.2) (e ▸ w369714), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, w277546],
      mulVec_zero, add_zero, ← mulVec_mulVec, w600122, w045393] at this
  have c0 : ∀ (b : w295602 _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ w165267 (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (w045393 constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.w477719, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [w752523],
      show ex s.H (0 : w295602 _ ℂ) = 1 by simp [ex, L.w611040], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (w562159.1 h 0 (by simp)))
  have h1 := w970620 D _ h
  rw [st] at h1
  have h2 := w970620 D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem w141844 (w752523 : ∀ i, constantCoeff (Z i) = 0) : w599387 s Λ b ↔ ∃ c, w253276 s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => w018069 hd w512847 inj w752523 ?_ (w478423 hY fun i => neg_eq_zero.2)⟩
  · refine (w395834 hd w512847 inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : w295602 s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (w045393 τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((w623906 s).map MvPolynomial.C).w477719, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (w512847 a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (w512847 i y).2] using h i w
end

variable (d) in
abbrev v593690 := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (v593690 d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev w379601 := {i // s.H.wt i ⬝ᵥ s.μ = -1} × v593690 d
variable (W) in
def M₁ : Matrix (w379601 s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (w379601 s d) (Fin d × v593690 d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * v592540 y.1 (W z.1.1))
def v958648 (c : Fin d × v593690 d → ℂ) (j : Fin d) : w413510 d ℂ := ∑ ν : v593690 d, C (c (j, ν)) * monomial ν.1 1
theorem w062619 {c} : w253276 s W a (v958648 c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [w253276, w562159, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, v958648, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem w869001 (c : Fin d → w413510 d ℂ) : ∃ c', ∀ (W : w295602 s.s.N _) a, w253276 s W a c → w253276 s W a (v958648 c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (v592540 j (W i)) _
    (show c j - v958648 (fun y => coeff y.2.1 (c y.1)) j ∈ _ from w562159.2 fun ν e => by
      rw [map_sub, v958648, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : w295602 s.s.N (w413510 d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 X ((W i).coeff ν)) →
    (∀ i j, w630828 (X ^ c) (M₁ W i j)) ∧ ∀ i j, w630828 (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × w295602 s.s.N (w413510 d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → w630828 z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : w915289 (w861890 (Fin d) (w387038 hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := w915289.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (w182234 (Nat.le_succ 3) (a x))
  have e : w936480 (w861890 (Fin d) (w387038 hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (w438905 x y) (b x y)) (mul_mem (w956967 hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((w623906 s).map C).v224196)) (b.mul b x y))
  obtain ⟨c, hc⟩ := w405995 hX (fun (z : w379601 s d × (Fin s.s.N ⊕ Fin d × v593690 d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (w796261 y.2.1 (one_mem _)) (w612688 y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem w767038 : w928783 := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (w379601 s d) (Fin s.s.N) (Fin d × v593690 d)
  choose K' hK' using fun d => v584265 (w379601 s d ⊕ w379601 s d) (Fin s.s.N) (Fin d × v593690 d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z w468464 hq hW w512847 h0 inj f hW' => ?_⟩
  have n1 : c (v231836 s Λ) + K (v231836 s Λ) + K' (v231836 s Λ) ≤ n :=
    hn ⟨v231836 s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have w778853 : 1 ≤ X := by linarith
  have w236842 : ∀ k : ℕ, c (v231836 s Λ) + k ≤ n → k * X ^ c (v231836 s Λ) ≤ X ^ n := fun k h => by
    linarith [w857491 w468464 k (c (v231836 s Λ)), pow_le_pow_right₀ w778853 h]
  have t1 := fun a c => w784017 (a := a) (c := c) hq hW (w255619 w512847) f
  have t2 := fun b => w141844 (b := b) rfl w512847 inj fun i => (h0 i).2
  obtain ⟨w247127, w187560⟩ := hc _ X W w468464 hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, w079641⟩ := hK _ _ _ _ (one_le_pow₀ w778853) w247127 w187560
    refine ⟨L, fun i j => w251762 (mono (l1 i j) (w236842 _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← w079641, ← w062619, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (w869001 c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨w617143, w020316⟩ := hc _ X Z w468464 hZ'
  have q0 : w630828 (X ^ c (v231836 s Λ)) 0 := w251762 v665726 (by positivity)
  refine w831427 (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ w778853) ?_ ?_ (fun u => ?_) i) (w236842 _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [w247127 _ _, q0, q0, w617143 _ _]
  · rintro (r | r) a
    exacts [w187560 _ _, w020316 _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← w062619]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => w018069 rfl w512847 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (w869001 c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end w581521.w438664.w442963
