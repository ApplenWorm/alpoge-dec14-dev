import Mathlib
import P.M81238

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix Complex NumberField w581521.w209888
open w692049 (w793557 w277309)
open E (w870640 w265173 v734540)

section w310340
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem w525885 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : w427199 m ℚ_[l]} (hA : w732326 a A) (hB : w732326 b B) :
    w732326 (a * b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem w756305 {a : ℝ} {A B : w427199 m ℚ_[l]} (hA : w732326 a A) (hB : w732326 a B) : w732326 a (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem w734802 {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (f : ι → w427199 m ℚ_[l])
    (h : ∀ i ∈ s, w732326 a (f i)) : w732326 a (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun i hi => h i hi j k)

theorem w488638 (c : ℕ) : w732326 1 ((c : w427199 m ℚ_[l])) := by
  intro i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split_ifs
  · simpa using Padic.norm_int_le_one (p := l) (c : ℤ)
  · simp

theorem w594711 {A : w427199 m ℚ_[l]} (hA : w732326 1 A) (k : ℕ) : w732326 1 (A ^ k) := by
  induction k with
  | zero => simpa using w488638 (l := l) (m := m) 1
  | succ k ih => rw [pow_succ]; simpa using w525885 zero_le_one zero_le_one ih hA

theorem w824022 {ε δ : w427199 m ℚ_[l]} {E : ℝ} (hE : 1 ≤ E) (hε : w732326 E ε) (w243958 : ε * ε = ε)
    (hδ : w732326 1 δ) (hc : Commute ε δ) (N : ℕ) : w732326 E ((ε - δ) ^ N) := by
  rw [sub_eq_add_neg, (hc.neg_right).add_pow]
  apply w734802 _ (by linarith)
  intro k _
  have h1 : w732326 1 ((-δ) ^ (N - k)) := w594711 (fun i j => by simpa using hδ i j) _
  have h2 : w732326 1 ((N.choose k : w427199 m ℚ_[l])) := w488638 _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    intro i j
    exact ((w525885 zero_le_one zero_le_one h1 h2) i j).trans (by simpa using hE)
  · rw [IsIdempotentElem.pow_eq w243958 hk.ne']
    have := w525885 (by linarith) zero_le_one (w525885 (by linarith) zero_le_one hε h1) h2
    simpa using this

theorem w067973 (c : ℚ_[l]) : ∃ (k s : ℕ), ‖c - (((k : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l])‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have w308160 : (0 : ℝ) < l := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hz : ‖(l : ℚ_[l]) ^ s * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  set z : ℤ_[l] := ⟨_, hz⟩ with w080598
  refine ⟨PadicInt.appr z s, s, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).mpr (PadicInt.appr_spec s z)
  rw [PadicInt.norm_def] at h
  have w239942 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : c - (((PadicInt.appr z s : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l]) =
      ((z - (PadicInt.appr z s : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) / (l : ℚ_[l]) ^ s := by
    rw [PadicInt.coe_sub, w080598]
    push_cast
    field_simp
  rw [key, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  calc _ ≤ (l : ℝ) ^ (-(s : ℤ)) * (l : ℝ) ^ s := by gcongr
    _ = 1 := by rw [_root_.zpow_neg, _root_.zpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem w472154 (a : ℤ) (t e : ℕ) (h : ‖((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ e) :
    ∃ z : ℤ, (l : ℚ) ^ e * ((a : ℚ) / (l : ℚ) ^ t) = z := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rcases le_or_gt t e with hte | hte
  · refine ⟨a * (l : ℤ) ^ (e - t), ?_⟩
    push_cast
    rw [← Nat.sub_add_cancel hte, pow_add, Nat.add_sub_cancel]
    field_simp
  · have h2 : ‖((a : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((t - e : ℕ) : ℤ)) := by
      have hc : ((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l]) = (a : ℚ_[l]) / (l : ℚ_[l]) ^ t := by
        push_cast; ring
      rw [hc, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      have ht : (l : ℝ) ^ t = (l : ℝ) ^ (t - e) * (l : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hte.le]
      rw [ht] at h
      have hpos : (0 : ℝ) < (l : ℝ) ^ (t - e) := pow_pos hl _
      have w056908 : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl _
      rw [← one_div, le_div_iff₀ hpos]
      have h' : (‖(a : ℚ_[l])‖ * (l : ℝ) ^ (t - e)) * (l : ℝ) ^ e ≤ 1 * (l : ℝ) ^ e := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h' w056908
    obtain ⟨z, hz⟩ := (Padic.norm_int_le_pow_iff_dvd a (t - e)).mp h2
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← Nat.sub_add_cancel hte.le, pow_add, Nat.add_sub_cancel]
    field_simp

theorem w889785 (A B : w427199 m ℚ) : (v734540 (A * B) : w427199 m ℚ_[l]) = v734540 A * v734540 B := by
  ext i j
  simp [v734540, Matrix.mul_apply]

theorem w002673 (A B : w427199 m ℚ) : (v734540 (A + B) : w427199 m ℚ_[l]) = v734540 A + v734540 B := by
  ext i j
  simp [v734540]

theorem w954303 (q : ℚ) (A : w427199 m ℚ) : (v734540 (q • A) : w427199 m ℚ_[l]) = (q : ℚ_[l]) • v734540 A := by
  ext i j
  simp [v734540]

theorem w545495 (A : w427199 m ℚ) (N : ℕ) : (v734540 (A ^ N) : w427199 m ℚ_[l]) = v734540 A ^ N := by
  induction N with
  | zero => ext i j; simp [v734540, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih => rw [pow_succ, w889785, ih, pow_succ]

theorem w811541 {ι : Type} (s : Finset ι) (f : ι → w427199 m ℚ) :
    (v734540 (∑ i ∈ s, f i) : w427199 m ℚ_[l]) = ∑ i ∈ s, v734540 (f i) := by
  ext i j
  simp [v734540, Matrix.sum_apply]

theorem w292424 (A : w427199 m ℤ) : w732326 1 (v734540 (w277309 A) : w427199 m ℚ_[l]) := by
  intro i j
  simpa [v734540, w277309] using Padic.norm_int_le_one (p := l) (A i j)

end w310340

theorem w176048 : w638533 := by
  intro F _ _ m ω l _ ε hO hε w759487
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; exact i.elim0
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have w308160 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have w239942 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have w962639 : ∀ a ∈ v734540 (l := l) '' Set.range ω, ∀ b ∈ v734540 (l := l) '' Set.range ω, Commute a b := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩ _ ⟨_, ⟨g, rfl⟩, rfl⟩
    show _ * _ = _ * _
    rw [← w889785, ← w889785, ← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ a ∈ Submodule.span ℚ_[l] (v734540 (l := l) '' Set.range ω), ∀ q ∈ v734540 (l := l) '' Set.range ω,
      Commute a q := by
    intro a ha q hq
    induction ha using Submodule.span_induction with
    | mem x hx => exact w962639 x hx q hq
    | zero => exact Commute.zero_left q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have hmul : ∀ f : F, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * f) := by
    intro f
    have h1 : IsAlgebraic ℤ f :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic f)
    obtain ⟨d, hd, hi⟩ := IsAlgebraic.exists_integral_multiple h1
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  obtain ⟨r, c, g, hsum⟩ := Submodule.mem_span_set'.mp hε
  have hg : ∀ i, ∃ y : F, (v734540 (ω y) : w427199 m ℚ_[l]) = (g i : w427199 m ℚ_[l]) := by
    intro i; obtain ⟨_, ⟨y, rfl⟩, h⟩ := (g i).2; exact ⟨y, h⟩
  choose f hf using hg
  choose d w579870 hdi using fun i => hmul (f i)
  let b : Fin r → 𝓞 F := fun i => ⟨(d i : F) * f i, hdi i⟩
  have hbv : ∀ i, ((b i : 𝓞 F) : F) = (d i : F) * f i := fun i => rfl
  let c' : Fin r → ℚ_[l] := fun i => c i / (d i : ℚ_[l])
  have w540642 : ∀ (z : ℤ) (A : w427199 m ℚ), (v734540 ((z : w427199 m ℚ) * A) : w427199 m ℚ_[l]) = (z : ℚ_[l]) • v734540 A := by
    intro z A
    rw [show ((z : w427199 m ℚ) * A) = z • A by rw [zsmul_eq_mul]]
    ext i j
    simp only [v734540, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have w053781 : ∀ (z : ℕ) (A : w427199 m ℚ), (v734540 ((z : w427199 m ℚ) * A) : w427199 m ℚ_[l]) = (z : ℚ_[l]) • v734540 A := by
    intro z A
    rw [show ((z : w427199 m ℚ) * A) = z • A by rw [nsmul_eq_mul]]
    ext i j
    simp only [v734540, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hε' : ε = ∑ i, c' i • (v734540 (ω (b i)) : w427199 m ℚ_[l]) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (v734540 (ω ((b i : 𝓞 F) : F)) : w427199 m ℚ_[l]) = (d i : ℚ_[l]) • (g i : w427199 m ℚ_[l]) := by
      rw [hbv, map_mul, map_intCast, w540642, hf i]
    have hd : (d i : ℚ_[l]) ≠ 0 := by exact_mod_cast w579870 i
    rw [h1, smul_smul]
    congr 1
    simp only [c']
    field_simp
  choose k s w099518 using fun i => w067973 (l := l) (c' i)
  let q : Fin r → ℚ := fun i => (k i : ℚ) / (l : ℚ) ^ s i
  let x : F := ∑ i, (q i : F) * (b i : F)
  let S : ℕ := ∑ i, s i
  have hsle : ∀ i, s i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  let y : 𝓞 F := ∑ i, ((k i * l ^ (S - s i) : ℕ) : 𝓞 F) * b i
  have hyx : ((y : 𝓞 F) : F) = ((l ^ S : ℕ) : F) * x := by
    simp only [y, x, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : (l : F) ^ S = (l : F) ^ (S - s i) * (l : F) ^ (s i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsle i)]
    have w826719 : (l : F) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [q]
    push_cast
    rw [hS]
    field_simp
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖ε i j‖) w239942
  have w359727 : w732326 ((l : ℝ) ^ e) ε := by
    intro i j
    refine le_trans ?_ he.le
    calc ‖ε i j‖ ≤ ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (ε i j)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖ε i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have he1 : (1 : ℝ) ≤ (l : ℝ) ^ e := one_le_pow₀ w239942.le
  let Q : w427199 m ℚ_[l] := v734540 (ω x)
  have w723079 : Q = ∑ i, ((q i : ℚ) : ℚ_[l]) • (v734540 (ω (b i)) : w427199 m ℚ_[l]) := by
    simp only [Q, x]
    rw [map_sum, w811541]
    refine Finset.sum_congr rfl fun i _ => ?_
    have w972332 : ω ((q i : ℚ) : F) = algebraMap ℚ (w427199 m ℚ) (q i) := by
      rw [← eq_ratCast (algebraMap ℚ F) (q i)]
      exact ω.toRatAlgHom.commutes (q i)
    rw [map_mul, w972332, ← Algebra.smul_def, w954303]
  let δ := ε - Q
  have w345761 : δ = ∑ i, (c' i - ((q i : ℚ) : ℚ_[l])) • (v734540 (ω (b i)) : w427199 m ℚ_[l]) := by
    simp only [δ]
    rw [hε', w723079, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have w016309 : w732326 1 δ := by
    rw [w345761]
    apply w734802 _ zero_le_one
    intro i _
    obtain ⟨A, hA⟩ := hO (b i)
    rw [hA]
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h2 := w292424 (l := l) A u v
    calc _ ≤ 1 * 1 := mul_le_mul (w099518 i) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have w076847 : Commute ε Q := hcomm ε hε Q ⟨ω x, ⟨x, rfl⟩, rfl⟩
  have hεδ : Commute ε δ := (Commute.refl ε).sub_right w076847
  have w314142 : ∀ N : ℕ, w732326 ((l : ℝ) ^ e) (Q ^ N) := by
    intro N
    have w308868 : Q = ε - δ := by simp only [δ]; abel
    rw [w308868]
    exact w824022 he1 w359727 w759487 w016309 hεδ N
  have w023342 : ∀ N : ℕ, ∀ i j, ∃ z : ℤ, (l : ℚ) ^ e * ((ω x) ^ N) i j = z := by
    intro N i j
    obtain ⟨A, hA⟩ := hO (y ^ N)
    have hy' : ((y ^ N : 𝓞 F) : F) = ((l ^ (S * N) : ℕ) : F) * x ^ N := by
      have h0 : ((y ^ N : 𝓞 F) : F) = ((y : 𝓞 F) : F) ^ N := map_pow (algebraMap (𝓞 F) F) y N
      rw [h0, hyx, mul_pow]
      push_cast
      rw [pow_mul]
    have h1 : (w277309 A) i j = ((l ^ (S * N) : ℕ) : ℚ) * ((ω x) ^ N) i j := by
      rw [← hA, hy', map_mul, map_natCast, map_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : ((ω x) ^ N) i j = (A i j : ℚ) / (l : ℚ) ^ (S * N) := by
      rw [eq_div_iff (pow_ne_zero _ w308160)]
      have h3 : (w277309 A) i j = (A i j : ℚ) := rfl
      rw [h3] at h1
      push_cast at h1
      rw [h1, mul_comm]
    have h4 := w314142 N i j
    simp only [Q] at h4
    rw [← w545495] at h4
    have h5 : (v734540 ((ω x) ^ N) : w427199 m ℚ_[l]) i j = ((((ω x) ^ N) i j : ℚ) : ℚ_[l]) := rfl
    rw [h5, h2] at h4
    obtain ⟨z, hz⟩ := w472154 (l := l) (A i j) (S * N) e h4
    exact ⟨z, by rw [h2]; exact hz⟩
  let φ : w427199 m ℤ →ₗ[ℤ] w427199 m ℚ :=
    (AddMonoidHom.mk' (fun B : w427199 m ℤ => ((l : ℚ) ^ e)⁻¹ • w277309 B) (by
      intro B C
      rw [← smul_add]
      congr 1
      ext i j
      simp [w277309])).toIntLinearMap
  have w462571 : ∀ N : ℕ, (ω x) ^ N ∈ LinearMap.range φ := by
    intro N
    choose z hz using w023342 N
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    have w635673 : ((l : ℚ) ^ e) ≠ 0 := pow_ne_zero _ w308160
    show ((l : ℚ) ^ e)⁻¹ * (z i j : ℚ) = _
    rw [← hz i j]
    field_simp
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  haveI : IsNoetherian ℤ (LinearMap.range φ) := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ω x} : Set (w427199 m ℚ))) ≤ LinearMap.range φ := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨N, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact w462571 N
  have w770318 : IsIntegral ℤ (ω x) :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) _ (Algebra.subset_adjoin rfl)
  have w314189 : IsIntegral ℤ x := (isIntegral_algHom_iff ω.toIntAlgHom ω.injective).mp w770318
  obtain ⟨A, hA⟩ := hO ⟨x, w314189⟩
  have hA' : ω x = w277309 A := hA
  have w858117 : ε = Q + δ := by simp only [δ]; abel
  rw [w858117]
  have w556976 : Q = v734540 (w277309 A) := by simp only [Q]; rw [hA']
  rw [w556976]
  exact w756305 (w292424 A) w016309

end w581521.E7
