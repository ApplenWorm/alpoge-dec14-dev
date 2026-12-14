import P.M89280
import P.M65945
import P.M99878
import P.M10674
import P.M03765
import P.M19092
import P.M84051
import P.M88122

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

namespace v646900
theorem w235173 {L : Type*} [w694147 L] (u w : w560912 L) : (u ⊞₂ w).w219048 = u.w219048 ⊞₂ w.w219048 := by
  symm
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

theorem w054164 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by
  nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)
theorem w918746 {x x' : w560912 𝔏} {c : ℝ} (h : v.b x' (v.v885041 x) - w530770 x.w219048 x'.w219048 ≤ c)
    (h' : v.b x (v.v885041 x') - w530770 x'.w219048 x.w219048 ≤ c) :
    dist x.w219048 x'.w219048 ^ 2 - 6 * c - 4 * (w225675 x.w219048 * √c) ≤ dist (v.v885041 x) (v.v885041 x') ^ 2 := by
  have short : ∀ y z, dist (v.v885041 y) (v.v885041 z) ≤ dist y.w219048 z.w219048 := fun y z => (v.w453492 y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').w219048 = x.w219048 ⊞₂ (2 : ℝ≥0) • x'.w219048 := by
    rw [w235173, w560912.w500733]
  have w830730 : w530770 x.w219048 x'.w219048 + 2 * w225675 x'.w219048 ^ 2 ≤ w530770 x'.w219048 (x.w219048 ⊞₂ (2 : ℝ≥0) • x'.w219048) := by
    have := w828581 x'.w219048 x.w219048 ((2 : ℝ≥0) • x'.w219048)
    rwa [w659468, w206583, w044525, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.v885041 (x ⊞₂ x')) (v.v885041 x) ≤ w225675 x'.w219048 := E.v307400.w458089 v x x'
  have d₁₂ : dist (v.v885041 (x ⊞₂ x')) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ w225675 x'.w219048 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.w219048 = x'.w219048 ⊞₂ x'.w219048 := by
      simpa only [one_smul, one_add_one_eq_two] using (w224828 1 1 x'.w219048).symm
    rw [two, w235173, e]
    simpa only [dist_self, zero_add, w809199] using w933315 x.w219048 x'.w219048 x.w219048
        (x'.w219048 ⊞₂ x'.w219048)
  have w257801 : w225675 x'.w219048 ^ 2 - 2 * (c / 2) ≤
      (dist (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine w054164 ?_
    have w994276 := (abs_le.1 (E.v307400.w569390 v x' (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.w429547 x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have w305471 : dist (v.v885041 (x ⊞₂ x')) (mid (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((w283495 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have w278090 : w225675 x.w219048 ^ 2 - 2 * (c + w225675 x.w219048 * √c) ≤
      dist (v.v885041 x') (mid (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine w054164 ?_
    have w994276 := (abs_le.1 (E.v307400.w569390 v x (v.v885041 x') (v.v885041 (x ⊞₂ x')))).1
    have low := (v.w429547 x (x ⊞₂ x')).1
    have sup := w828581 x.w219048 x.w219048 x'.w219048
    have w881442 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.v885041 x') (v.v885041 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl w305471)) (w603083 x.w219048)
    rw [w235173] at low
    rw [w206583] at sup
    rw [w044525] at h'
    linarith
  have side : dist (v.v885041 x') (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤
      w225675 x.w219048 ^ 2 + w225675 x'.w219048 ^ 2 + 2 * w530770 x.w219048 x'.w219048 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, v758105, w909958, w889675, w659468, NNReal.coe_ofNat]
    linarith
  have cn := w283495 (v.v885041 x) (v.v885041 (x ⊞₂ (2 : ℝ≥0) • x')) (v.v885041 x')
  rw [v758105, dist_comm]
  linarith
end v646900

theorem w240976 : w797978 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.w429547 x x').1)
      (w044525 x.w219048 x'.w219048 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).w219048 = mid x.w219048 x'.w219048 := by
    rw [w560912.w500733, v646900.w235173, w275544, one_div]
  have w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.v885041 x) ≤ 1 / 2 * dist x.w219048 x'.w219048 := by
    refine (v.w453492 _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, w525881 _ _ w755921]
  have d₂ : dist (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.v885041 x') ≤ (1 - 1 / 2) * dist x.w219048 x'.w219048 := by
    refine (v.w453492 _ _).1.trans_eq ?_
    rw [mean, mid, w038080 _ _ w755921]
  have w305471 : dist (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.v885041 x) (v.v885041 x')) ≤
      √(2 * c + w225675 x.w219048 * √c) := by
    refine Real.le_sqrt_of_sq_le ((w283495 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := v646900.w918746 v h h'
    linarith
  have w075877 := v.w144505 T (v.v885041 x) (v.v885041 x') _ w755921
  have w994276 := (abs_le.1 (E.v307400.w569390 v T (v.v885041 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))
      (mid (v.v885041 x) (v.v885041 x')))).1
  have := mul_le_mul_of_nonneg_left w305471 (w603083 T.w219048)
  rw [mid] at w994276 this
  linarith

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 v896959
open w439130.E (v936915 w932892 w060389)

namespace w453938

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem w365919 {τ : Type} (Z : τ → v936915) : w932892 Z Z 0 := by
  simp [w932892, w080701.v780494]

theorem w359721 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    w673423 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (w286084 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [v489398, Fintype.sum_sum_type, w286084]

theorem w644979 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    w673423 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (w286084 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [v489398, Fintype.sum_sum_type, w286084]

theorem w766499 {A : v166225} (P : A.w682678) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527)
    (hw : w999350 P w) (hw' : w999350 P w') : w999350 P (w286084 w w') := by
  unfold w999350 w012146 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (w080701.w702044 (P.1 : ℕ))
    (w080701.w702044 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, w286084]

end w453938

theorem w744118 : w783535 := by
  intro w656394 w929565 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP w512847 hZ' h
    h' ht
  have hF := w453938.w766499 P w w' h.1 h'.1
  have w456755 : ∀ {τ : Type} [Fintype τ] (X : τ → v936915), w060389 1 X = X :=
    fun X => funext fun _ => w080701.w046331.w708128 _
  have hl : S.w557519 P (Sum.elim Z Z') (w286084 w w' ∘ Sum.inl) a y e p := by
    have := (w929565 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 w512847
      (by rw [w456755]; exact w453938.w365919 Z) (w453938.w359721 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.w557519 P (Sum.elim Z Z') (w286084 w w' ∘ Sum.inr) a' y' e' p := by
    have := (w929565 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [w456755]; exact w453938.w365919 Z') (w453938.w644979 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.w557519 P (Sum.elim Z Z') (w286084 w w') (w272303 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((w656394 S P (w286084 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.w557519 P (Sum.elim Z Z') (w286084 w w') (w272303 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((w656394 S P (w286084 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (w929565 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : w272303 a (0 : σ' × Fin n → ℝ≥0) + w272303 0 a' = w272303 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [w272303]
  rwa [hw] at hsum

end w439130.w906888.w682013

end

end

namespace w439130.w906888.w682013

private theorem w880156 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (w140411.v490912 z) ∧
      z - Real.log (w140411.v490912 z) ≤ z / 2 + Real.log 2 := by
  have hm : w140411.v490912 z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ w140411.v490912 z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have w508645 : (w140411.v490912 z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have w895458 : Real.exp (z / 2) < w140411.v490912 z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have w463900 : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) w508645
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ w140411.v490912 z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem w024223 (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (w140411.w926195 x p z).card ≤ 2 ^ p
  | 0, z => by simp [w140411.w926195]
  | p + 1, z => by
    simp only [w140411.w926195]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (w024223 x p _) (w024223 x p _))

private theorem w700573 {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ w140411.w926195 x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [w140411.w926195, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ w140411.w926195 x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [w140411.w926195, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := w880156 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem w057901 : w092376 := by
  intro x p z hx hz
  refine ⟨w024223 x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := w700573 hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end w439130.w906888.w682013

section

open NumberField Module
noncomputable section
namespace w439130.w906888.w682013

private theorem w638636 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'

theorem w065288 : w849595 := by
  intro w154915 A n S₀ ξ w727006 hκ cont
  obtain ⟨-, w725415, -⟩ := w154915 A.F
  choose s hs using w725415
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      w727006 := w727006
      W := S₀.W.sigma s
      pmin := S₀.pmin
      w794754 := S₀.w794754
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      w963999 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      w392597 := S₀.w392597
      w806956 := S₀.w806956
      η := S₀.η
      one_le := S₀.one_le
      w890138 := S₀.w890138 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) :=
          Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤
      (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have w573381 := w638636 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have w667311 := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have w961853 : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [v501792.card, v166225.dim, w836812]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith

end w439130.w906888.w682013

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

namespace w597945
section Weights
variable {n : ℕ} (j : Fin n)
theorem w753223 (l : ℕ) : w499190 (fun i => w685963 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [w499190, Finset.sum_eq_single j (fun i _ h => by simp [w685963, h]) (by simp)]
  simp [w685963]
theorem w757406 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)
        (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem w067928 (l : ℕ) : w499190 (fun i => w685963 j (true, i)) l = if l + 1 ≤
    j then 1 else 0 := by
  rw [w499190, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
      j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [w685963, if_true]; split_ifs <;> rfl, w757406 j fun i => if l ≤
                    i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem w903596 : w004246 (fun i => w685963 j (false, i)) fun i =>
    w685963 j (true, i) := fun l => by
  simp only [w753223, w067928]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem w414012 (κ : ℝ) :
    w075803.v296260 n κ (fun i => w685963 j (false, i)) - w075803.v296260 n κ
        (fun i => w685963 j (true, i)) = κ := by
  rw [w075803.v296260, w075803.v296260, Finset.sum_eq_single j (fun i _ h => by simp [w685963, h])
      (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 =
        j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [w685963, if_true]; split_ifs <;> simp, w757406 j fun i =>
                      ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [w685963]
    ring
  · simp [w685963, Nat.eq_zero_of_not_pos h]
theorem w529149 {A : v166225} (S : v501792 A n) :
    S.κ ≤ w113447 S (w685963 j) 0 ^ 2 ∧ w113447 S (w685963 j) 0 ^ 2 ≤
        n * S.κ * (∑ q, (w685963 j q : ℝ)) ^ 2 := by
  have w450000 := S.w963999
  have w586492 : ∀ x y, 0 ≤ v376252 Bool n S.κ x y := fun x y => by unfold v376252; split_ifs <;> positivity
  have g1 : ∀ x y, v376252 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold v376252
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ w450000
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (w685963 j x : ℝ) * v376252 Bool n S.κ x y * w685963 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (w586492 x y)) (NNReal.coe_nonneg _)
  simp only [w113447, w915440, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y)
        (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y,
          (w685963 j x : ℝ) * v376252 Bool n S.κ x y * w685963 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [w685963, v376252, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul,
        mul_one, min_self]
    exact le_mul_of_one_le_left w450000 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y)
        (mul_nonneg (w685963 j x).coe_nonneg (w685963 j y).coe_nonneg)
    linarith
end Weights

def w284285 {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def v467792 {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem w780854 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    w673423 (fun v => v + shift N v) (w284285 w 0) (w284285 w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩,
      fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [v489398, w284285, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
        mul_left_comm, mul_assoc]
theorem w162352 {A : v166225} {𝒜 : Type} (P : A.w682678) (w : 𝒜 → A.v129527) (s : A.v129527) :
    (Matrix.of fun α l => P.2 (w284285 w s α l)) =
      w771942 (fun _ : Unit => false) (fun _ => true) (P.2 s)
          (Matrix.of fun α l => P.2 (w284285 w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [w284285, w771942]
theorem w534021 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) =
    2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem w887932 (K : ℕ) : ∑ v : Fin (K + 2), (v467792 v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold v467792; split_ifs <;> simp, w534021]
  ring
theorem w274152 (w755921 : w312431) {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : ℕ}
    {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (w575353 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, w225675 (z v) = r) (hy : ∀ v, w225675 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (v467792 v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [w534021]
    field_simp
    ring
  · have w881442 := dist_triangle (u v) (v467792 v • y v) (z v)
    have hu := hu v
    unfold v467792 at w881442 hu
    split_ifs at w881442 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at w881442 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) w575353.le
    · have := w755921 (y v) (z v) r e (hz v) (hd v) w575353 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) w575353.le
theorem w965740 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (w450000 : 0 ≤ k) (e0 : 0 ≤ e) (w146188 : 0 < lam)
    (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (w400965 : 0 ≤ G) (w979360 : G ≤ lam ^ 2 / 2)
    (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg w450000 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d])
        (half_pos w146188)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) w450000
end w597945

end w439130.w906888.w682013

end

end
