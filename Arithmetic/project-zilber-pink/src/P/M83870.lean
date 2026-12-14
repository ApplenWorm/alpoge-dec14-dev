import P.M07048
import P.M34871

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w925767
open Matrix Module Complex w581521.L w581521.Top.U w581521.H.w543396 w581521.w234091.w634216 w581521.Top.w959494
open w851932 (w509195 w022064)
open w692049 (w793557)
open H (v665522)
open w933418 (w940399)
variable {n : ℕ} {D : w063846} {x y : w295602 D.n ℝ} {α β : w427199 D.n ℚ} {d d' : ℕ}

theorem w699727 (c : D.w296332 y) (K : Top.w559729) [FiniteDimensional ℚ K] [IsGalois ℚ K] (w182341 : I ∈ K) (w983981 : ∀ i, v337716 y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → w509195, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.v463352 D g ∧ w343542 g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod := by
  classical
  let ι : w427199 D.n K →+* w427199 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have w942729 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have w575353 : D.w046811 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, w983981 i⟩, w600122 _ _⟩
  have w475049 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.v132842 y ∈ ι.range := neg_mem (w942729 _ w475049 _ (add_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2)))
  have r2 : D.pm y ∈ ι.range := w942729 _ w475049 _ (sub_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (w810138.F.w094303 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((v665522 D y a).map σ) (v665522 D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.w046811 y)) (D.w046811 y) := by
      have := w343292 (L := D.L) (v337716 y) (σ.symm ∘ v337716 y)
      rw [show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, w611040] at this
      exact (congrArg (Commute · _) (w600122 σ.symm.toRingHom (v337716 y))).mpr (sub_eq_zero.1 this.symm).symm
    exact w802578 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((w802578 a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a w488808 a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have w079641 := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 w079641 ⊢
  obtain ⟨m, hm⟩ : v665522 D y a ∈ ι.range := add_mem (add_mem (w942729 _ w488808 _ r1) (w942729 _ (inv_mem w488808) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (v665522 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (w079641 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, w079641 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, w731638⟩ : w954675 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ v337716 y = v337716 y := by
    rw [eg]
    refine List.prod_induction (fun M => w954675 D.L M ∧ IsUnit M ∧ M *ᵥ v337716 y = v337716 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := w205603 c.1 a0
    have z : v665522 D y a *ᵥ (σ.symm ∘ v337716 y) = σ.symm ∘ v337716 y := by
      rw [w208144 a (s := 0) (by rw [v926915, smul_mulVec, show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, smul_zero, zero_smul])]
      simp [v157470]
    refine ⟨w883293 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (v665522 D y a) (σ.symm ∘ v337716 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ v337716 y = v337716 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : w343542 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((w801708 _ y).trans ((congrArg (· *ᵥ v337716 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans w731638)) i)
  exact ⟨of g, w366866 c.1 g1 g2 fx, fx, eg⟩

theorem w912447 {A : w427199 n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : w427199 n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem v817523 {A B : w427199 n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := w912447.1 h; let ⟨b, e'⟩ := w912447.1 h'
  w912447.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem w110854 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨w949582.mul h'.1 h.1, fun y a => by
  change w343542 (α * β) *ᵥ y ∈ _
  rw [w932100, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem w138600 (h : w940399 D D d α) (h' : w940399 D D d' β) : w940399 D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', w110854 b b', γ' * γ, w110854 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨v817523 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ v817523 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem w991288 (h : w940399 D D d α) : ∃ β, w940399 D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem w463832 (lv : F.w249175) {γ} (h : γ ∈ D.w499190 3) : w940399 D D 1 (w430843 γ) :=
  have k := fun γ (h : γ ∈ D.w499190 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, w430843 γ⁻¹, k _ (inv_mem h), (w619373 γ).2, (w619373 γ).1, fun i j => by simp [w430843]⟩
theorem w209710 (h : D.Hom D α) (e : w343542 α *ᵥ x = x) (σ : w509195) : ad D.L ℂ (v674267 x σ) * w246276 ℂ α = w246276 ℂ α * ad D.L ℂ (v674267 x σ) := by
  rw [w949582.v508012 ℂ h.1, v674267, ← v458770, mulVec_smul, show w246276 ℂ α *ᵥ v337716 x = v337716 x from (congrArg (· *ᵥ v337716 x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((w801708 _ x).symm.trans (congrArg v337716 e))]
theorem w356084 {p : ℕ} (v : w793557 p) (hx : x ∈ D.X) (h : D.v463352 D α) (e : w343542 α *ᵥ x = x) (a : w246276 ℂ α ∈ (w662836 v.w173738).matrix) {M}
    (b : M ∈ (w662836 v.w173738).matrix) (i : w246276 ℂ α * M = 1) : ∃ d, d.Coprime p ∧ w940399 D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, w246276, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : w246276 ℂ α⁻¹ = M := by rw [← mul_one (w246276 ℂ α⁻¹), ← i, ← mul_assoc, ← w675402, f, w568596, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (w993876 v (a _ _)).mul_left (w993876 v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (w366866 hx (w954675.v308409 (w949582.v508012 ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (w343542 α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← w932100, f, w261683, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem w217892 (a : ℂ) (σ : w509195) : (v665522 D x a).map σ = σ a • w804872 (ad D.L ℂ (v674267 x σ)) + (σ a)⁻¹ • w415392 (ad D.L ℂ (v674267 x σ)) +
    (1 - w804872 (ad D.L ℂ (v674267 x σ)) - w415392 (ad D.L ℂ (v674267 x σ))) := by
  have s : ∀ (c : ℂ) (M : w427199 D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [w186937, v665522, w957593, w992889, w804872, w415392, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem w827799 (a : ℂ) (σ : w509195) {s : ℂ} {z} (e : ad D.L ℂ (v674267 x σ) *ᵥ z = s • z) : (v665522 D x a).map σ *ᵥ z = v157470 (σ a) s • z := by
  simp only [w217892, w804872, w415392, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, v157470]
  module
theorem w350033 {R : Subring ℂ} {a : ℂ} {σ : w509195} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, v674267 x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (v665522 D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : w427199 D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (v674267 x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have w456038 : w804872 _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have w475049 : w415392 _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact w217892 a σ ▸ add_mem (add_mem (s _ a1 _ w456038) (s _ a2 _ w475049)) (sub_mem (sub_mem (one_mem _) w456038) w475049)
theorem w959575 {ι : Type} {M : ι → w427199 n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def w731930 (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem w915672 {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : w793557 p) {a b : ℂ} {k k' : ℤ}
theorem w564647 (h : IsIntegral ℤ a) : v.ν a ≤ 1 := w082776 { w662836 v.w173738 with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem w233766 (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using v547905 v.w173738 h
theorem w589874 (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact w042047 v.w173738 (by rwa [map_mul, w233766 v h, one_mul]) h
theorem w730079 (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (v157470 a k - 1) < 1 ∧ v157470 (2 * a) k * w731930 k = 2 * v157470 a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (w233766 v h).symm)
  obtain rfl | rfl | rfl := w915672 l
  · simp [v157470, w731930]
  · refine ⟨?_, by simp [v157470, w731930]; ring⟩
    rwa [show v157470 a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [v157470]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, w233766 v h,
      inv_one, one_mul]
  · exact ⟨by simpa [v157470] using h, by simp [v157470, w731930]⟩
theorem w436688 (w734003 : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * w731930 k / 2 - 1) < 1) (h' : v.ν (b * w731930 k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => v791575 v.w173738 v.hp.1 (w851932.v176317 v) fun q =>
    w734003 (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : w731930 k ∣ 6 ^ 2 ∧ w731930 k' ∣ 6 ^ 2 ∧ w731930 k - w731930 k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := w915672 l <;> obtain rfl | rfl | rfl := w915672 l' <;> decide
  have w780697 : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have w747348 := w233766 v h'
  rw [map_div₀, map_mul, u _ t.2.1, w780697, mul_one, div_one] at w747348
  have := w175868 v.w173738 (w175868 v.w173738 h h') (show v.ν ((a - b) * w731930 k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, w780697, mul_one, div_one])
  rw [show _ - _ - (a - b) * w731930 k / 2 = b * (w731930 k - w731930 k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, w780697, w747348] at this
  simp at this
end

def w682062 (D : w063846) {p : ℕ} (v : w793557 p) (x : w295602 D.n ℝ) (δ : w427199 D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ w940399 D D d δ) ∧ w933418.v159054 δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, w933418.v083616 δ *ᵥ z = b • z → ad D.L ℂ (I • v337716 x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ w022064 δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ w022064 δ, v.ν (b - b') < 1 → wt b = wt b'
theorem v675756 (c : D.w296332 x) {N p : ℕ} (w807418 : D.v699124 (D.v804134 x) N) (v : w793557 p) (w734003 : ¬ p ∣ 6) (w069785 : ¬ (p : ℤ) ∣ N * (w825663 D.L ℤ).det)
    (K : Top.w559729) [FiniteDimensional ℚ K] [IsGalois ℚ K] (w182341 : I ∈ K) (w349351 : ∀ i, v337716 x i ∈ K) (o : w851932.One v K) :
    ∃ δ, w682062 D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := w699727 c K w182341 w349351
  obtain ⟨a, a1, a2⟩ := w788783 v.w173738 v.hp.1.ne_zero (w851932.v176317 v) o.2
  have w780697 : v.ν 2 = 1 := by
    simpa using v791575 v.w173738 v.hp.1 (w851932.v176317 v) (t := 2) fun q => w734003 ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, w780697, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [w780697] using w233766 v a1
    · exact w233766 v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, w731638⟩ := t a a.2 a0
  rw [List.map_map] at w731638
  have hi : ∀ σ i, v674267 x σ i ∈ w662836 v.w173738 := fun σ i => by
    have := w564647 v (w133797 c w807418 σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, v791575 v.w173738 v.hp.1 (w851932.v176317 v) w069785, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ w662836 v.w173738 := (map_inv₀ v.ν 2).trans_le (by rw [w780697, inv_one])
  have w560602 : ∀ τ, (s τ a)⁻¹ ∈ w662836 v.w173738 := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, w066881, w894543⟩ : w246276 ℂ g ∈ (w662836 v.w173738).matrix ∧ ∃ M ∈ (w662836 v.w173738).matrix, w246276 ℂ g * M = 1 := by
    rw [w246276, w731638]
    refine List.prod_induction (fun A : w427199 D.n ℂ => A ∈ (w662836 v.w173738).matrix ∧ ∃ M ∈ (w662836 v.w173738).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, w042049⟩ ⟨w087246, M', w105579, w358612⟩ => ⟨mul_mem p1 w087246, M' * M, mul_mem w105579 p2, by
        rw [mul_assoc, ← mul_assoc B, w358612, one_mul, w042049]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨w350033 t2 (hi _) (a3 τ).le (w560602 τ), _, w350033 (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact w560602 τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(w205603 c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → w246276 ℂ g *ᵥ z = b • z → ad D.L ℂ (v674267 x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * w731930 k / 2 - 1) < 1 := fun b z k z0 w456038 e1 e2 => by
    obtain ⟨u, ⟨u1 : w246276 ℂ g *ᵥ u = b • u, w991243 : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := w560522 (F := fun τ => ad D.L ℂ (v674267 x (s τ)))
      (fun τ => w321284 c.1 _) (fun _ _ => w942524 c (v080706 c _) (v080706 c _)) Finset.univ.toList
      (V := w410163 (w246276 ℂ g) b ⊓ w410163 (ad D.L ℂ (v674267 x (.refl ℂ))) k) (fun τ w m => ⟨w840330 (w209710 g1.2.2 g2 _) _ w m.1,
        w840330 (w942524 c (v080706 c _) (v080706 c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ w525533 w607539 using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [w246276, w731638, Function.comp_def, w959575 fun τ => w827799 a (s τ) (w607539 τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show v674267 x (s 1) = v674267 x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem w182341 (w349351 i)⟩, w607539] at w991243
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 w991243)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := w915672 (w525533 τ) <;> simp [v157470, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (w730079 v a1 w456038).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact w589874 v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => w589874 v) (by simp) fun τ m =>
        (w730079 v (a2 τ (Finset.ne_of_mem_erase m)) (w525533 τ)).1) (w730079 v a1 w456038).1
  have ex : ∀ b ∈ w022064 g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * w731930 k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := w889202.1 m
    let ⟨u, u1, u0, k, w456038, w475049⟩ := v496380 (w321284 c.1 _) (w840330 (w209710 g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 w456038 u1 w475049).imp_right fun w => ⟨k, w456038, w⟩
  refine ⟨g, w356084 v c.1 g1 g2 m1 w066881 w894543, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * w731930 k / 2 - 1) < 1, fun z b => wt (w321284 c.1 (.refl ℂ))
      (w209710 g1.2.2 g2 _) fun u k u0 w456038 e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (w889202.2 ⟨u, u0, e1⟩)).2
    exact w436688 v w734003 w456038 this.1 (key b u k u0 w456038 e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact w436688 v w734003 this.1 t'.1 this.2 t'.2
end w581521.w925767
