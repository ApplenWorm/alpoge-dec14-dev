import P.M14075
import P.M72091

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.Ab
open w399838.H w399838.H.G
open w399838.K (Sc w219439 o097893)
variable {s : Sc} {D : w063846} {c c₁ c₂ i j : ℕ}
open Matrix Complex w581521.L w581521.w063846 Filter
open w581521.N.w019269 (w508730 w863079 v729306 w778835 w638569 w700150 w144235 w200230 w127223 w812872)
open w581521.N.w593959 (v674267 v579514)
open w810138.w527224 (w488775 v968609)
open w810138.w527224.G (w006661 w267958 w001993 w914652 w021302)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem w621472 {ξ : X → w295602 D.n ℂ} (h : w622715 s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (w622715 s w 1 6 fun x => D.e2 (ξ x)) ∧ w622715 s w 1 8 fun x => v674267 (D.e2 (ξ x)) :=
  have := z.o153732
  have : w622715 s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [w063846.e2, pow_two]
    exact (w622715.v122109.add h).add ((h.v153197 h).smul (2 : ℂ)⁻¹)
  ⟨this, ((w622715.const z.w484959.2).v153197 this.v159054).v153197 (.const z.w484959.1)⟩
theorem w643200 {y : X → w295602 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (w622715 s w 1 6 fun x => D.pm (y x)) ∧ w622715 s w 1 6 fun x => D.v132842 (y x) := by
  have := z.o153732
  have e : ∀ y : w295602 D.n ℝ, ‖v337716 y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : w622715 s w 1 3 fun x => D.w046811 (y x) := .v179057 z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).v121055 (h.v153197 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.v153197 h)).smul (2 : ℂ)⁻¹).v480196
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem w206175 {y : X → w295602 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → w427199 D.n ℂ} (k : w622715 s w m i v) (b : Bool) :
    w622715 s w m (i + 9) fun x => w683382 (y x) (v x) b := by
  have := z.o153732
  obtain ⟨a, c⟩ := w643200 z h
  cases b
  exacts [((a.v153197 k).r (w622715.v122109.v121055 a)).up _, (((w622715.v122109.v121055 c).v153197 k).r c).up _]
end
theorem w279835 (ch : N.w722121) (w109143 : N.w781405) (w476996 : Z s D) : w506854 D (s.v836415 25) := by
  have := w476996.o153732
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := w621472 w476996 (w622715.v179057 w476996 (w := fun (p : w295602 D.n ℝ × w427199 D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ w488775 p.2.2 p.2.1)
    fun p B b h => .inl (w476996.co _ h.1))
  obtain ⟨w747348, w583709⟩ := w621472 w476996 (w622715.v179057 w476996 (w := fun (p : w295602 D.n ℝ × (Bool → w427199 D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, w488775 p.2.2 (p.2.1 b)) fun p B b h => .inl (w476996.co _ h.1))
  have w462446 := w206175 w476996 (y := Prod.fst) (fun p B h => .inr h.2.1) ((w747348.v153197 ((w622715.wt fun _ _ h => h.2.2 false).add
    ((w622715.v122109.v121055 (w643200 w476996 (y := fun _ => D.y₀) fun _ _ _ => .inl w476996.w253539).1).v153197 (.wt fun _ _ h => h.2.2 true)))).r w583709)
  have w456038 := fun b => (w206175 w476996 (y := fun _ => D.y₀) (fun _ _ _ => .inl w476996.w253539)
    ((a2.v153197 (.wt fun _ _ h => w914652.2 h.2)).r a1) b).up 25
  have w475049 := (((w462446 false).add (w462446 true)).smul 2).up 25
  unfold w622715 w399838.H.w641763 at w456038 w475049
  beta_reduce at w456038 w475049
  intro z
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
open Pointwise in
theorem w354997 (lv : F.w249175) [w219439 s D.n 0] [w219439 s c₁ 9] [w219439 s c₂ 9] (hs : w676155 D c₁) (hg : w753260 D.n c₂) : w213904 s 25 (w533028 D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : w219439 s e 12 := ⟨he ▸ o097893 s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := w153357 s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨o097893 s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh w573381 τ hτ _ h0 hη hw => ?_⟩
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
