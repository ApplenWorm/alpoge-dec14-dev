import P.M85176
import P.M87340
import P.M79308
import P.M90223
import P.M79974
import P.M47300
import P.M79434

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w729266
open w581521 w581521.H w581521.L w581521.H.w543396 Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : w063846} {y : w295602 D.n ℝ} {a : ℂ} {M M' N : w427199 D.n ℂ}

theorem w430255 (σ : ℂ ≃+* ℂ) (a : ℂ) (M : w427199 D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : w427199 D.n ℂ := ad D.L ℂ (σ ∘ v337716 y)
theorem w150780 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (v926915 D.L (v337716 y)) = σ I • J D y σ :=
  (w430255 σ _ _).trans (congrArg (σ I • ·) (w600122 σ.toRingHom (v337716 y)))
theorem v879467 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.v132842 y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [w957593, w992889, w804872, w415392, w430255, map_sub, map_add, map_mul, w150780, map_inv₀, map_ofNat, and_self]
theorem w217892 (σ : ℂ ≃+* ℂ) : (v665522 D y a).map σ = σ a • σ.mapMatrix (D.v132842 y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.v132842 y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [v665522, w430255, map_sub, map_add, map_one, map_inv₀]
theorem w220439 {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.v132842 y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(v879467 σ).1, (v879467 σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem v062926 {x : w295602 D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [w217892, (v879467 σ).1, (v879467 σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def w213904 (M : w427199 D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem w213904.v888293 (h : w213904 D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ w907115 (p N k)
variable (c : D.w296332 y)
include c
theorem w765352 (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := w343292 (L := D.L) (v337716 y) (σ.trans τ.symm ∘ v337716 y)
  rw [show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, w611040] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [w600122, w600122, show τ.toRingHom ∘ σ.trans τ.symm ∘ v337716 y = σ ∘ v337716 y from funext fun _ => τ.apply_symm_apply _] at this
theorem v489398 (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : w213904 D y ((v665522 D y a).map σ) ∧
    (v665522 D y a).map σ * σ.mapMatrix (D.v132842 y) = σ a • σ.mapMatrix (D.v132842 y) ∧
    (v665522 D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (v665522 D y a).map σ *
      (1 - σ.mapMatrix (D.v132842 y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.v132842 y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (w906345 (connectedComponentIn_subset _ _ c.1) : v692636 D.L (v337716 y))
  rw [map_mul, map_mul, w150780] at h
  obtain ⟨e1, e2, w694113, w033666⟩ := w778835 h (v879467 σ).1 (v879467 σ).2 ((map_ne_zero σ).2 a0)
  rw [w217892, ← w033666]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ v337716 y, fun N k => by rw [w758509, w758509]; exact ((k σ).smul_right _).smul_right _,
    by rw [w758509, w758509]; rfl⟩, e1, e2, w694113⟩
theorem w213904.v939193 (h : w213904 D y M) (h' : w213904 D y M') : Commute M M' := h'.v888293 fun σ => (h.v888293 (w765352 c σ)).symm
theorem w336098 (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : w213904 D y (l.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod :=
  List.prod_induction (w213904 D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => w512220 Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', w512220, exp_add_of_commute _ _ (p' _ fun σ => (p _ (w765352 c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [w611040]; exact .zero_right _, by rw [w611040, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (v489398 c a0 σ).1)
theorem w213904.v728589 (h : w213904 D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := w600122 (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.w490972.w681559, ← w108612, show v337716 (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    w512220, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← w384924, ← e, r]
  have := (p _ (w765352 c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, w600122, w600122, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ v337716 y = σ ∘ v337716 y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => w981416 rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := w220439 ((w336098 c a0 l).v888293 (w765352 c σ))
    obtain ⟨-, e1, e2, w694113⟩ := v489398 c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (w509548 (π := 1) p e1 (by rw [v, map_one]) ih x) (w509548 q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (w509548 (((Commute.one_left _).sub_left p).sub_left q) w694113 rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem v343061 {K : w870640} [FiniteDimensional ℚ K] [IsGalois ℚ K] (w182341 : I ∈ K) (w983981 : ∀ i, v337716 y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (w079641 : ∀ τ, τ ∈ l) (w488808 : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : w427199 D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod := by
  let ι : w427199 D.n K →+* w427199 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have w942729 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have w575353 : D.w046811 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, w983981 i⟩, w600122 _ _⟩
  have w475049 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.v132842 y ∈ ι.range := neg_mem (w942729 _ w475049 _ (add_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2)))
  have r2 : D.pm y ∈ ι.range := w942729 _ w475049 _ (sub_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2))
  obtain ⟨m, hm⟩ : v665522 D y a ∈ ι.range := add_mem (add_mem (w942729 _ w488808 _ r1) (w942729 _ (inv_mem w488808) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (v665522 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (v489398 c a0 _).1.v939193 c (v489398 c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (w079641 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, w079641 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem w962180 (w109143 : w810138.F.w781405) (gp : w926680.v508713) {K : w870640} [FiniteDimensional ℚ K] [IsGalois ℚ K] (w182341 : I ∈ K) (w983981 : ∀ i, v337716 y i ∈ K)
    {O : ValuationSubring ℂ} (w488808 : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : w427199 D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (v665522 D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ w625294 D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (w109143 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, w079641⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := v343061 c w182341 w983981 hs l1 w079641 (inv_mem w488808) i0
  obtain ⟨g', e'⟩ := v343061 c w182341 w983981 hs l1 w079641 w488808 a0
  have mm : ∀ u w : w427199 D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', w624951.w562731.w566256 (fun σ τ => (v489398 c a0 σ).1.v939193 c (v489398 c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (w205603 c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have w780697 : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : w240050.v083616 D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : w295602 D.n ℝ, (∀ σ, J D y σ *ᵥ v337716 x = 0) → W.w039537 (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show v337716 (W.w039537 (g * g) x) = v337716 x from (w801708 _ x).trans ((congrArg (· *ᵥ v337716 x) q).trans
      (by rw [← mulVec_mulVec, e, v062926 h, v062926 h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (w213904 D y) e).mpr (w336098 c i0 _)).v728589 c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.w093127 (g * g) ∈ W.w997872 D := by
    rw [show W.w093127 (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have w425014 := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv w780697,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 w780697))).trans (Fintype.card_fin _), rfl, w234091.w634216.w883293 (Rat.castHom ℝ) w425014.1.2,
      w425014.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (w729349 z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (v337716 y)) (v337716 (w729349 z)) j
    rw [show (ad D.L ℂ (v337716 y)).map σ.toRingHom = J D y σ from w600122 σ.toRingHom _, show σ.toRingHom ∘ v337716 (w729349 z) = v337716 (w729349 z) from
      funext fun k => by simp [v337716, w729349], w108612, ← w801708, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (w605519 _ _).trans (neg_eq_zero.2 (w174737 c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine w235344 ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact w509548 (w220439 (σ := .refl ℂ) ((w336098 c i0 _).v888293 (w765352 c _))).2 (v489398 c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open w060607 K.v783589
variable {R m : ℕ} {z w : ℂ}
theorem w090652 (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (w411932 R)
theorem w664120 (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (w411932 R))
theorem w498055 {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (w411932 R)
theorem v957874 (b : w524132 R) (e : A 1 R = m) {t : ℤ} (h : w123946 R z) (h' : w123946 R w) (l : |t| ≤ R) : w123946 m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  w758391 (w467931 (w758391 h (w180749 4 R)) (w722621 (w511838 l (one_le_two.trans o)) h' o) (o.trans (w180749 4 R)))
    ((w461592 (k := 8) b).trans_eq e)
theorem v840495 (b : w524132 R) (h : w123946 R z) : w357067 R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (w085240 R z h).2.2.2.2.1, fun σ =>
  (w085240 R _ ((w085240 R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem w563144 (b : w524132 R) : w123946 R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem w823678 (h : w436018 ℝ R y) (i) : w123946 R (v337716 y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : w224615 D R) (h : w436018 ℝ R y) (k : w123946 R a) {g : w427199 D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod) : w599178 (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : w618418 R.factorial (1 + 1 + 1) (ad D.L ℂ (v337716 y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .v078602 ((Fintype.card_fin _).trans_le n') fun k => (v840495 b (w823678 h k)).mul (v840495 b (w511838 (s.2.1.2 k i j) (by omega)))
  have h1 : w618418 R.factorial 4 (v926915 D.L (v337716 y)) := (w618418.smul (v840495 b (w563144 b)) h0 :)
  have h2 := v840495 b (w085240 R _ (w511838 (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : w618418 R.factorial 15 (D.v132842 y) := by rw [w957593]; exact (w618418.smul h2 ((h1.mul n' h1).v121055 o h1) :)
  have q : w618418 R.factorial 15 (D.pm y) := by rw [w992889]; exact (w618418.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : w618418 R.factorial 66 (v665522 D y a) := (((w618418.smul (v840495 b k) p).add o (w618418.smul (v840495 b (w085240 R a k).2.2.1) q)).add o
    ((w618418.v122109.v121055 o p).v121055 o q) :)
  have v := w618418.v227210 n' (f := fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := w357067.v343061 (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((w498055 (w664120 R) (r.trans (w090652 R))).trans_eq (w541192 1 1 R))
  generalize A 2 R = B at w
  have w579066 : 0 < R.factorial ^ d := by positivity
  refine w399838.K.w669762.w327260 (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos w579066 w579066).trans_le w) (Int.natCast_ne_zero.2 w579066.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem w177191 : w831670 := fun w109143 gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, w524132 (A j R) := fun j => le_trans s.1 (w214441 j R)
  obtain ⟨f, -, ζ, w617143, w020316, w209388, -, w574720⟩ := w397363 R {z | w123946 R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := w670872 f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have w182341 := IntermediateField.subset_adjoin ℚ {z : ℂ | w123946 R z} (w563144 s.1)
  have w983981 := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | w123946 R z} (w823678 h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | w123946 R z} = K at *
  have : NumberField K := {}
  have w776711 : ζ ∈ K := w209388.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← w209388, IntermediateField.adjoin_zero] at w182341
    exact (IntermediateField.mem_bot.1 w182341).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((w090652 _).trans_eq (w541192 1 1 R))).trans (Nat.self_le_factorial _)
  have w066881 : (A 2 R).factorial ≤ A 3 R := (w664120 _).trans_eq (w541192 1 2 R)
  have li := fun z (a : w123946 (A 2 R) z) => (w085240 _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 w066881 li
  have w278090 : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, w776711⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (w109143 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (w085240 _ _ ((w085240 _ ζ w617143).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, w776711⟩ = σ ζ from (e ⟨ζ, w776711⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, w802905, w538570⟩ := v485645 w278090
  have k : w123946 (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using v957874 (b 3) (w541192 1 3 R) (t := -m) (w511838 (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (w203318 w617143 (w599283 (by norm_num) R)) (by simpa using w066881)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := w962180 c w109143 gp w182341 w983981 (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, w776711⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (w278090 (algebraMap K ℂ)))) w802905 fun σ ⟨τ, t1, t2⟩ => by
      have a : w123946 (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using v957874 (b 1) (w541192 1 1 R) (t := -1) w617143 ((w085240 _ ζ w617143).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact v791575 w802905 (w538570 _ (isIntegral_natCast m)) (w538570 _ w020316) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ w209388.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (w538570 _ (li _ a)) (w538570 _ (li _ (w085240 _ _ a).2.2.1))
  have sz := fun a (k : w123946 (A 4 R) a) g e => w412931 (size (w892406 s (w214441 4 R)) (w914524 h (w214441 4 R)) k (g := g) (l := l)
    (l1.trans (w574720.1.trans (w599283 (by norm_num) R))) e) ((w541192 2 4 R).trans_le (w599283 (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (w085240 _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end w399838.w561525.w729266
