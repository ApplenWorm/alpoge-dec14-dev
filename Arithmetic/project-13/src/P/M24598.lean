import P.M89280
import P.M11322
import P.M99878

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

namespace w530675

variable {p : ℕ} [Fact p.Prime]

theorem w698487 {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : v608917 p) {M : Matrix σ 𝒜 (v608917 p)}
    (hM : w012146 M) :
    w012146 (w771942 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold w012146 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → w080701.w702044 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w771942, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem w205372 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* v608917 p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (w025540 top bot (fun _ => c) w α l)) =
      w771942 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [w025540, w771942, map_add, map_sum, apply_ite f, map_mul]

end w530675

theorem w611968 : w310130 := by
  intro w869096 w694869 w388331 A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (w869096 S).mono ((w869096 S).and hrep (w388331 S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, w573381⟩, w929644, hunit, w418967⟩
  have w702338 : w012146 (w771942 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    w530675.w698487 hinj _ hfr
  have w511102 : w999350 P (w025540 top bot (fun _ => s) w) := by
    unfold w999350
    rw [w530675.w205372]
    exact w702338
  refine ⟨w511102, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (v608917 P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.v163401 P).M.F := fun v =>
      S.ξ P.1 E (w771942 top bot ((N v : ℤ) : v608917 P.1) M) a with w964859
  set Y := S.ξ P.1 E (w771942 top bot (P.2 s) M) a with w474468
  have hy : ∀ v, S.v749107 (w025540 top bot (fun _ => (N v : A.v129527)) w) a P E = y v := fun v => by
    simp only [w964859, v501792.v749107, w530675.w205372, map_intCast, hM]
  have hY : S.v749107 (w025540 top bot (fun _ => s) w) a P E = Y := by
    simp only [w474468, v501792.v749107, w530675.w205372, hM]
  have w245841 : S.v749107 (w025540 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [w474468, v501792.v749107, w530675.w205372, hM]
    exact cont.w515110.smul _ _ _ _ hU w702338
  set r := w113447 S a 0 with w125413
  have w981415 : w225675 Y = r := hY ▸ ((w694869 S P _ E hP w511102 hU).metric a a).2.1
  have hny : ∀ v, w225675 (y v) = r := fun v => hy v ▸ ((w694869 S P _ E hP (w573381 v).1 hU).metric a a).2.1
  have w143865 : w225675 (S.ξ P.1 E M a) = r := ((w694869 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.w420401 P (z v)) (y v) ≤ e := fun v => hy v ▸ (w573381 v).2 E hE
  have w645393 : Function.Injective fun v => w910115 (N v : ZMod P.1) :=
      w550942.w001125.comp w929644
  have w994276 := (w603710 (A.v163401 P).mass P.1 w645393 (fun v => A.w420401 P (z v)) y (w356867 (P.2 s))).1
  have w945234 := (w603710 (A.v163401 P).mass P.1 w645393 y y (w356867 (P.2 s))).2
  set h := v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) y (w356867 (P.2 s)) with hh
  have w459568 := cont.w482450 E M a top bot k N y (P.2 s) hU hfr hinj hint w929644 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (w771942 top bot (N v : v608917 P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, w143865, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at w459568
  have hip : k * r ^ 2 - μ ≤ w530770 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have w240097 : w225675 h ≤ k * r := w945234.trans_eq (by simp [hny])
  have w965006 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [w903466.v758105, w903466.w889675, w903466.w659468, w981415, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (w603083 h) w240097 2
    nlinarith
  have hsum : ∑ v, dist (A.w420401 P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [w245841]
  calc dist (A.w420401 P (C.v892529 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.w420401 P (C.v892529 s)) (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v))
          (w356867 (P.2 s))) +
        dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v))
            (w356867 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end w439130.w906888.w682013

end

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.w289083
open w357961 w357961.w075803 w903466
open w439130.E.w816080 (v405171)

theorem w211986 {L : Type} [w694147 L] {y : w560912 L} (h : w560388.v645707 y) : y.v463997 = 0 := by
  rw [w560912.v463997, h]
  exact integral_id_gaussianReal

theorem w173972 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem w851739 {L : Type} [w694147 L] {y : w560912 L} (h : w560388.v645707 y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.v311397 A) y ≤ 2 * w225675 y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := w560912.w387374 A y
  rw [show y.v008408 = _ from h, w560388.v878938.w144996 (w225675 y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|w225675 y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      w225675 y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((w977512 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := w173972 hA' (w225675 y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := w462433 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ w225675 y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * w225675 y ^ 4 / A ^ 2 := by
      have : 0 ≤ w225675 y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * w225675 y ^ 2 / A) ^ 2 := by ring

theorem w316830 {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (w573381 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := w573381 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := w573381 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem w025927 {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (v608917 p)} (h : w012146 M) {α γ : σ} (w713276 : α ≠ γ) (χ : v608917 p) :
    w012146 (M.updateRow α (M α + χ • M γ)) := by
  unfold w012146 at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact w316830 h w713276 _

theorem w206917 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : v405171 top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : w025540 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [w025540, hs.2]

theorem w404238 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : v405171 top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    w025540 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (w025540 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (w025540 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [w025540, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [w025540]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section w178761
variable {A : v166225} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w491004 (S : v501792 A n) (a b : σ × Fin n → ℝ) : w915440 S a b = w915440 S b a := by
  unfold w915440
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : v376252 σ n S.κ y x = v376252 σ n S.κ x y := by
    unfold v376252
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem w581628 (S : v501792 A n) (a b : σ × Fin n → ℝ) :
    w915440 S (fun x => a x - b x) (fun x => a x - b x) = w915440 S a a + w915440 S b b - 2 * w915440 S a b := by
  have h : w915440 S (fun x => a x - b x) (fun x => a x - b x) =
      w915440 S a a - w915440 S a b - w915440 S b a + w915440 S b b := by
    simp only [w915440, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, w491004 S b a]
  ring

end w178761

theorem _root_.w439130.w906888.w682013.w557836 : w121293 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).w515110
  have hip : ∀ a b, w530770 (S.v749107 w a P E) (S.v749107 w b P E) = w915440 S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, w225675 (S.v749107 w a P E) = w113447 S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [w113447, h0, ← hip, w206583, Real.sqrt_sq (w603083 _)]
  have hnormal : ∀ a, w560388.v645707 (S.v749107 w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, w211986 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [w113447, w581628, ← hip, ← hip, ← hip, w206583, w206583, ← v758105, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [v501792.v749107, C.w163620 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab w579418
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw w579418
    rw [v501792.v749107, v501792.v749107, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, w999350 P (w025540 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, w499190 (fun j => a (top β, j)) l ≤
            w499190 (fun j => a (bot β, j)) l) →
          S.v749107 (w025540 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.v749107 w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : w025540 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [w025540]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, w715738⟩ := ih
        set w₀ := w025540 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have w713276 : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (w025540 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : v608917 P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [w404238 hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, w206917 hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold w999350
          rw [mat]
          exact w025927 frame w713276 _
        · rw [← w715738 a cond, v501792.v749107, v501792.v749107, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.w381272 E _ a (top b) (bot b) 0 _ w713276 hU frame fun m => by simpa using hl m
    have e : w025540 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        w025540 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact w851739 (hnormal a) hx

end w439130.w906888.w682013.w289083

end

end
