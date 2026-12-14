import P.M34773
import P.M38721

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.Ab
open Matrix Complex w581521.L w581521.w063846 Filter
open w581521.N.w019269 (w508730 w863079 v729306 w778835 w638569 w700150 w144235 w200230 w127223 w812872)
open w581521.N.w593959 (v674267 v579514)
open w810138.w527224 (w488775 v968609)
open w810138.w527224.G (w006661 w267958 w001993 w914652 w021302)
variable {D : w063846} {y : w295602 D.n ℝ}

def w683382 (y : w295602 D.n ℝ) (v : w427199 D.n ℂ) : Bool → w427199 D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.v132842 y) * v * D.v132842 y
theorem w990904 {u v : w427199 D.n ℂ} (h : D.w746031 (u - v) y) : w683382 y u = w683382 y v := by
  rw [w063846.w746031, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem w699496 (h : y ∈ D.X) (v : w427199 D.n ℂ) : D.w746031 (v - (w683382 y v false + (1 - D.pm y) * w683382 y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := w638569 (w778835 h)
  have b : D.v132842 y * D.v132842 y = D.v132842 y := w127223 (w144235 (w778835 h))
  have c : D.pm y * D.v132842 y = 0 := (w200230 (w700150 (w778835 h))).2
  have d : D.v132842 y * D.pm y = 0 := (w812872 (A := D.w046811 y) (X := v729306 (D.w046811 y)) (by
    simp only [v729306, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [w063846.w746031, w683382]
  generalize D.pm y = m at *
  generalize D.v132842 y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem w837430 (h : y ∈ D.X) {z : w427199 D.n ℝ} (e : w387423 y y z = 0) : D.w746031 (z.map ofReal) y := by
  have c : Commute (D.w046811 y) (z.map ofReal) := by
    rw [w063846.w046811, w108612]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.v132842 y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [w063846.w746031, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from w638569 (w778835 h), show D.v132842 y * D.v132842 y = D.v132842 y from w127223 (w144235 (w778835 h))]
  simp
theorem w626455 {z : w427199 D.n ℝ} {μ : ℝ} (h : w488775 μ ((2 : ℂ) • (w683382 y (z.map ofReal) false + w683382 y (z.map ofReal) true))) :
    w488775 μ (w387423 y y z) := fun i j => by
  have e : ∀ a w : w427199 D.n ℝ, (2 : ℂ) • (N.w019269.w693447 (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.w019269.w693447 (ofRealHom.mapMatrix a)) +
      (1 - v729306 (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * v729306 (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.w019269.w693447, v729306, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [w683382, w063846.pm, w063846.v132842, w063846.w046811, w108612]
  refine Eq.trans ?_ (congrArg (fun A : w427199 D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [w775884]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem w269027 {ξ : X → w295602 D.n ℂ} (h : w924499 w 1 fun x => ad D.L ℂ (ξ x)) :
    (w924499 w 1 fun x => D.e2 (ξ x)) ∧ w924499 w 1 fun x => v674267 (D.e2 (ξ x)) :=
  have : w924499 w 1 fun x => D.e2 (ξ x) := by
    simp only [w063846.e2, pow_two]
    exact ((w924499.const 1).add h).add ((h.v153197 h).smul _)
  ⟨this, ((w924499.const _).v153197 this.v159054).v153197 (.const _)⟩
theorem w974970 {y : X → w295602 D.n ℝ} (h : w924499 w 1 fun x => D.w046811 (y x)) {v : X → w427199 D.n ℂ} (k : w924499 w m v) (b : Bool) :
    w924499 w m fun x => w683382 (y x) (v x) b := by
  have a := ((h.smul I).v121055 (h.v153197 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.v153197 h)).smul (2 : ℂ)⁻¹).v480196
  simp only [← pow_two] at a c
  cases b
  exacts [(a.v153197 k).r ((w924499.const 1).v121055 a), (((w924499.const 1).v121055 c).v153197 k).r c]
end
theorem w085426 {R S : Type} [NormedField R] [Norm S] {z : w427199 D.n R} {A : w427199 D.n S} {K μ : ℝ} (h : w488775 μ z) (k : w488775 (K * |μ|) A) :
    w488775 (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem w941228 (w589918 : v783488.w832119) (ch : N.w722121) (w109143 : N.w781405) : w368684 := fun D => by
  obtain ⟨c, -⟩ := w589918 D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have w236842 : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := w269027 (w924499.v179057 (w := fun (p : w295602 D.n ℝ × w427199 D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ w488775 p.2.2 p.2.1) _ fun p B b h => w236842 _ h.1 B b)
  obtain ⟨w747348, w583709⟩ := w269027 (w924499.v179057 (w := fun (p : w295602 D.n ℝ × (Bool → w427199 D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, w488775 p.2.2 (p.2.1 b)) _ fun p B b h => w236842 _ h.1 B b)
  have w462446 := w974970 (y := Prod.fst) (w924499.v179057 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((w747348.v153197 ((w924499.wt fun _ _ h => h.2.2 false).add ((w924499.const (1 - D.pm D.y₀)).v153197 (.wt fun _ _ h => h.2.2 true)))).r w583709)
  obtain ⟨k, w456038, w475049⟩ := ((eventually_all.2 fun b => (w974970 (y := fun _ => D.y₀) (.const _)
    ((a2.v153197 (.wt fun _ _ h => w914652.2 h.2)).r a1) b).ev).and (((w462446 false).add (w462446 true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
  have g : w508730 (N.w082629.w657071 _) fun ξ => D.e2 ξ := w863079.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((w508730.const (w825663 D.L ℂ)⁻¹).mul g.v159054).mul (w508730.const (w825663 D.L ℂ))).mul (w508730.const (z.map ofReal))).mul g
  have p : ∀ b, w508730 (N.w082629.w657071 _) fun ξ => w683382 D.y₀ (v674267 (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((w508730.const _).mul v).mul (w508730.const _)) (((w508730.const _).mul v).mul (w508730.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ w253539).2 y h
  have u := (w109143 D).1 _ (((w109143 D).2.2 _ w253539).2.1 _ t1)
  have w374330 := (((w109143 D).2.2 _ w253539).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (v579514 u)] at w374330
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((w374330 _).1 (w837430 h e)).1 ((w374330 _).1 (w837430 h e)).2),
    fun B μ b => ⟨fun q l => w085426 q (w456038 l (y, z, μ) B b ⟨h, q⟩), fun q r => w626455 ?_⟩⟩
  have := w085426 (r false) (w475049 (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← w990904 ((w374330 (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (v674267 _), mul_eq_one_comm.1 (v579514 u), one_mul, mul_one]
  exact w699496 w253539 _

theorem w741270 (h : y ∈ D.X) (z : w427199 D.n ℝ) : (4 : ℝ) • w387423 y y z =
    -(w387423 y y (w387423 y y (w387423 y y (w387423 y y (w387423 y y z)))) + (5 : ℝ) • w387423 y y (w387423 y y (w387423 y y z))) := by
  have k := (v286093.w409743 h).1
  simp only [w775884, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem w176592 {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def w415405 (n : ℕ) : w427199 n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem w436702 : w186321 := fun lv gram w395834 D => by
  obtain ⟨c₁, hs⟩ := w395834 D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := w021302 (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh w573381 τ hτ _ h0 hη hw => ?_⟩
  have w029510 : w681938 (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨w700477, n, w, hn, w721472, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB w573381 w029510 w029510
  have st : v601406 (ρ false) (ρ false) (w328107 (ρ false) (ρ false) A⁻¹ v) := fun γ => w469956 (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := v072991 w721472 sp
  have s0 : Stab (w387423 (τ false) (τ false)) (w328107 (ρ false) (ρ false) A⁻¹ v) := w237358 _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact w658843 lv F st hτ w585817 (by rw [h0]; exact zero_mem _) γ)
  have w971503 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ w971503 (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ w962675 hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (w006661 (w700477 _ _ (w721472 i)).1 hBe a.1 a.2))
    (li.map' (w415405 _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have w032096 : Continuous fun t : Bool → w295602 D.n ℝ => ad D.L ℝ (t false) :=
    (w447472 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := w176592 F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => w387423 (t false) (t false)
      (w678029 ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((w032096.matrix_mul continuous_const).sub (continuous_const.matrix_mul w032096)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (w074442 _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (w696644 (sub ⟨i, rfl⟩))) (s0 _ (w696644 (sub ⟨i, rfl⟩)))))
      simp only [w769228] at hs
      refine funext fun p => congrFun₂ (small li (w741270 ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le w971503) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, w079641, w166225⟩ := w721472 i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact w079641 b hb, by rw [← w166225, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨w747348, w583709⟩ := (w700477 _ _ (w721472 i)).2 _ rfl
      have := w267958 (w267958 (w001993.2 (w006661 w747348 hBe)) h1) (w001993.2 (w006661 w583709 hBe)) p q
      refine ((congrArg (fun A : w427199 D.n ℝ => ‖A p q‖) (w177758 lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ w971503 (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => w237358 _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (w696644 w585817))

end w581521.w399875.Ab
