module
public import P.M34956
public import P.M85458
public import P.M03355
public import P.M01722
public import P.M41619

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w357961.w560388 w903466 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem w605678 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) (s : Option ℤ) (hs : w702647 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (w050955 : i ∉ A) (w257781 : j ∉ A) (w568087 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : v780494 (fun ω => w798301 E i j s ω ≠ w568087 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, v780494 (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ w139207) :
    ∃ (E'' : I → w131897 → ZMod (p ^ n)) (L L' : w131897 → ZMod (p ^ n)) (Δ : Type) (Z' : w131897 → Δ),
      (w369767 fun ω α => E'' α ω) ∧ w999350 (E'' i) (E'' j) (w702647 p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (w475426 : w131897 → Δ'), Indep (E'' α) w475426 ∧ w704569 (v908891 L Z') (v908891 (E'' α) w475426) ∧
        w704569 (v908891 (E'' α) w475426) (v908891 L Z')) ∧
      w225675 (Cone.w784561 N (w072395 (w839212 S n b E i j))) ^ 2 ≤
        w225675 (Cone.w784561 N (w072395 (w839212 S n b E'' i j))) ^ 2 +
          10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * w176568 (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      w225675 (Cone.w784561 (insert (w702647 p s) N) (Function.update (w072395 (w839212 S n b E'' i j))
              (w702647 p s) (t • w851296 W (v908891 L Z')))) ^ 2 -
              10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * w176568 (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        w225675 (Cone.w784561 (insert (w702647 p s) N) (Function.update (w072395 (w839212 S n b E i j))
          (w702647 p s) (t • w851296 W Z))) ^ 2 := by
  classical
  have w404670 : 0 ≤ T := by linarith
  have w354103 : 0 ≤ w139207 := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨w336998, w534591⟩ : ∃ w336998 : I, w336998 = s.elim i fun _ => j := ⟨_, rfl⟩
  have w081204 := w743368.w685996 hij E s
  have hfr := fun G : I → w131897 → ZMod (p ^ n) => w743368.w778673 (p := p) hij G s
  have hcs := w743368.w585915 (i := i) (j := j) s
  have w713276 := w743368.w365504 hij s
  rw [← hc, ← hℓ] at w081204
  rw [← hc] at hfr
  rw [← hℓ, ← w534591] at hcs w713276
  simp only [← hℓ, ← w534591] at hfr
  set F : I → w131897 → ZMod (p ^ n) := w026286 E i j c with hF
  have w594631 : w369767 fun ω α => F α ω := w259887 hij hE c
  have w482188 : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have w032214 : w336998 ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have w786050 : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [w026286, Function.update_of_ne (fun h : α = i => w050955 (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have w591076 : ℓ ∈ B := Finset.mem_insert_self _ _
  have w490330 : w336998 ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨w713276, w032214⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem w482188
  have w539986 : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => w050955 (h ▸ Finset.mem_univ i)⟩)
  have w148014 : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast w539986
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : w131897 → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with w745764
  set w452652 : w131897 → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : w369767 (v908891 E' w452652) :=
    w063112.w523873 w594631 (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨w783851, w843751, w572169⟩ := w250976.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then w568087 z else κ β.1 z with hκ'
  have hτ' : v780494 (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ w568087 (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [w745764, hκ', if_pos hβ, hβ, h1]
      · have w393177 : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [w745764, hκ', if_neg hβ, w786050 _ w393177, h2 _ w393177]
    refine (v724198.w268309 himp).trans ?_
    · have h2 := w743368.w521121 A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, v780494 (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [w081204]
      rw [hx]; linarith
  have w588422 : Loc (v908891 (fun ω α => E α ω) Z) := Loc.v908891 hE.1 w512847.1
  obtain ⟨R, w286941, w384496⟩ := w264918 ({β // β ∈ B} → ZMod (p ^ n)) w588422
  have w429363 : Indep Z R := Indep.mono w384496.symm (w063112.w240671 _ _) (w063112.w656511 R)
  obtain ⟨U, Z'', w129980, hf1, hf2, hpU⟩ := w529257 w512847 w286941 w429363 κ' w783851 hτ'
  obtain ⟨w079495, w451310, w250091⟩ := w250976.1 w129980
  have w673609 : v780494 (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (v724198.w268309 himp).trans (by linarith)
  obtain ⟨w536638, w433467, w724047, w849026⟩ :=
    v724198.w791069 (L := U) (L' := E') (V := w452652) (E := w452652) w079495.1 w843751.1 w843751 w572169.symm
  rw [w063112.w030168 (A := fun ω => w452652 ω ≠ w452652 ω) fun ω h => h rfl, zero_add] at w849026
  set G : I → w131897 → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else w536638 ω ⟨α, h⟩ with hG
  have w690464 : w369767 fun ω α => G α ω :=
    w063112.w523873 (w250976.2 ⟨w079495, w433467, w724047.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have w927910 : v780494 (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(w536638 ω ≠ w452652 ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, w745764]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (v724198.w268309 himp).trans (by linarith)
  set E'' : I → w131897 → ZMod (p ^ n) := w026286 G i j (-c) with w005286
  have w281963 : w369767 fun ω α => E'' α ω := w259887 hij w690464 (-c)
  have w167635 : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [w005286, w743368.w885737 h i j (-c) α, hF, w743368.w246845 E hij c α ω]
  have w005232 : ∀ (s' : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E i j s' α ω ≠ w026286 E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (v724198.w344807 fun ω h => ?_).trans (w927910.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (w743368.w885737 (fun β => (w167635 ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have w754823 : ∀ (s' : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E'' i j s' α ω ≠ w026286 E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using w005232 s' α
  have w297803 : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have w467182 : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← w297803 α, w005286]; funext ω
    simp [w026286, Function.update_of_ne (fun h : α = i => w050955 (h ▸ hα))]
  set Z' := w769942.w293544 U Z'' ⟨ℓ, w591076⟩ with hZ'
  have w633831 := w769942.w524651 U Z'' (⟨ℓ, w591076⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G w336998, _, Z', w281963, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [w297803 ℓ w591076]; exact w769942.w136919 w129980 _
  · have w152759 := w769942.w524651 U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, w769942.w293544 U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [w467182 α hα]; exact w769942.w136919 w129980 _
    · rw [w297803 ℓ w591076, w467182 α hα]; exact w769942.w161581 w633831.1 w152759.2
    · rw [w297803 ℓ w591076, w467182 α hα]; exact w769942.w161581 w152759.1 w633831.2
  ·
    have h1 := w743368.w972683 S b hij hT hn hcard hb w536209 w354103 hτ w242877 E E'' hE w281963 w005232 N OnePoint.infty 0
      (by rw [show w225675 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → w131897 → ZMod (p ^ n),
        Function.update (w072395 (w839212 S n b E₀ i j)) OnePoint.infty 0 = w072395 (w839212 S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := w176568 (8 * Fintype.card I * τ) (3 * T ^ 2) with w121837
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ w139207 ^ 2 := sq_nonneg _
    have w944431 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : w139207 ^ 2 * T ^ 2 * φ ≤ w139207 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w944431 hB) hφ
    have w624511 : (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg w404670 4)) hφ)
    have hY : 0 ≤ w139207 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * w139207 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ)) := by
      ring
    have w694113 : 10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (w139207 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [w694113]
    linarith
  ·
    have w314780 : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have w143865 : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have w817782 : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul w314780 hn w143865 w404670
      nlinarith
    have w921091 : H R ≤ T ^ 2 := (w340130 w286941.1).trans w817782
    have w708910 : H (v908891 Z R) ≤ 3 * T ^ 2 := by
      have h1 := w340130 (Loc.v908891 w512847.1 w286941.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary w131897)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have w842435 : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' w842435.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : w225675 (t • w851296 W (v908891 Z R)) ≤ 2 * w139207 * T := by
      rw [w889675]
      have hF : w225675 (w851296 W (v908891 Z R)) ≤ 2 * T := by
        have h1 := w761826 (W := W) (Loc.v908891 w512847.1 w286941.1)
        have h0 : 0 ≤ w225675 (w851296 W (v908891 Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ w225675 (w851296 W (v908891 Z R)) := dist_nonneg
      have w846707 : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, v050344 (v908891 (fun ω α => E α ω) Z) (w072395 (w839212 S n b E i j) v) := by
      intro v w573381
      induction v using OnePoint.rec with
      | infty => exact absurd w573381 w814082
      | coe v0 =>
        show v050344 _ (w839212 S n b E i j (v0.val : ℤ))
        have hu := w259887 hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine w769942.w302132 ?_ (Cone.w320221 S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact w743368.w885737 (fun β => congrFun h1 β) i j _ α
    have h3 := w769942.w700449 hs (w072395 (w839212 S n b E i j)) w512847.1 w286941 w384496.symm w429363 hfix
      (w063112.w240671 _ _) t
    have w707145 : w851296 W (v908891 (G ℓ) Z') = w851296 W (v908891 Z R) := by
      rw [w297803 ℓ w591076]
      exact w715882 (w769942.w161581 w633831.1 hf1) (w769942.w161581 hf2 w633831.2)
    rw [w707145]
    have h2 := w743368.w972683 S b hij hT hn hcard hb w536209 w354103 hτ w242877 E'' E w281963 hE w754823 (insert (w702647 p s) N)
      (w702647 p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := w176568 (8 * Fintype.card I * τ) (3 * T ^ 2) with w121837
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ w139207 ^ 2 * T ^ 2 := by
      have w846707 : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ w139207 ^ 2 := pow_le_pow_left₀ w846707 ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left w921091 (sq_nonneg _)
        _ ≤ w139207 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have w532320 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have w944431 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * w139207 ^ 2 * T ^ 2 * φ + w139207 ^ 2 * T ^ 2 ≤
        10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ w139207 ^ 2 := sq_nonneg _
      have w058584 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 w532320) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have w574061 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ w139207 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : w139207 ^ 2 * T ^ 2 ≤ w139207 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left w944431 hB
      have s1 : w139207 ^ 2 * T ^ 2 * φ ≤ w139207 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right w058584 hA'
      have w624511 : (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg w404670 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * w139207 ^ 2 * T ^ 2 * φ + w139207 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ)) + w139207 ^ 2 * T ^ 2 := by ring
      have w694113 : 10 ^ 3 * w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (w139207 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 4 * φ)) := by ring
      have w033666 : 2 * (N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (w139207 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ w139207 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg w404670 4)
      rw [e2, w694113]
      rw [w033666] at s2
      linarith
    push_cast at h2
    linarith

end w883580.Field
