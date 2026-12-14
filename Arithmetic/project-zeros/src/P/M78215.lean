module
public import P.M43038
public import P.M37888
public import P.M69489
public import P.M16512
public import P.M21962
public import P.M87467
public import P.M73837

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w387129

theorem w685363 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → w354910 L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)) (hFa : ∀ i, E.w323743 m (a i) (q i))
    (hX : E.w295295 X) : v050344 (fun ω i => X i ω) (E.S.v040221 (E.w158919 a q X)) := by
  have hfix : v050344 (fun ω i => X i ω) (E.w158919 a q X) := by
    show v050344 _ (w381257 Finset.univ fun i => E.ℛ.w293067 (a i) (q i) (X i))
    refine w883580.Field.v690086.w761649.w526773 E.w Finset.univ (v887503.w918122 _) fun i _ => ?_
    have w630299 : w733139 E.w E.sc E.w229224 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.w654594, E.w989337, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) w630299 (hFa i).2.2.2.2 (w673995 E X hX i)
    have w990265 : w704569 (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact w990265 _ _ (congrFun hg ω)
  intro g hg
  rw [← w920300.w379801.w136935 E.S g (E.w158919 a q X), hfix g hg]

theorem w452350 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → w354910 L) (s : w354910 L) (w388578 w989692 : ι → ℕ)
      [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i))
      (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (a i) (w388578 i)) →
      (∀ i, E.w323743 m s (w989692 i)) → E.w328791 m r (E.Z ^ k')⁻¹ s → (∀ i, E.v886155 m r (w989692 i)) →
      E.w295295 X → E.w295295 D → w369767 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      w530770 (E.S.v040221 (E.w158919 a w388578 X)) (E.S.v040221 (E.w158919 (fun _ => s) w989692 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨w151872, hI⟩ := w920300.w541013.w184827.w046455 (L := L) κ (k + κ + 1)
  obtain ⟨w335936, hM⟩ := w696611 (L := L) κ
  refine ⟨0, max w151872 w335936, ?_⟩
  intro E hE ι _ _ m r a s w388578 w989692 _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) w989692 D (fun ω i => X i ω)
    (E.S.v040221 (E.w158919 a w388578 X)) hcard hFs hXD (w685363 E m a w388578 X hFa hX)
  have n746359 := hM E (hE.mono (le_max_right _ _)) m a w388578 X hcard hFa (w673995 E X hX)
  have hr : w225675 (E.S.v040221 (E.w158919 a w388578 X)) = w225675 (E.w158919 a w388578 X) :=
    w920300.w379801.w704844.w659298 E.S (E.w158919 a w388578 X)
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : E.Z ≠ 0 := by positivity
  rw [w044525]
  calc w530770 (E.S.v040221 (E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 a w388578 X))
        ≤ w225675 (E.S.v040221 (E.w158919 a w388578 X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ w019127), mul_one]
theorem w028005 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → w354910 L) (s : w354910 L) (w388578 w400433 w989692 : ι → ℕ)
      [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w400433 i)] [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i))
      (W : ∀ i, w131897 → w778835 E.w.D (w400433 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (a i) (w388578 i)) →
      (∀ i, E.w323743 m (c i) (w400433 i)) → (∀ i, E.w323743 m s (w989692 i)) → E.w328791 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.v886155 m r (w989692 i)) → E.w295295 X → E.w295295 W → E.w295295 D →
      w369767 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      w530770 (E.S.v040221 (E.w158919 a w388578 X)) (E.S.v040221 (E.w158919 c w400433 W)) ≤
        w530770 (E.S.v040221 (E.w158919 a w388578 X ⊞₂ E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c w400433 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', w752463, hO⟩ := w452350 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := w042788 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨w229224, hR⟩ := w125329 (L := L) κ (k + 1)
  obtain ⟨w335936, hM⟩ := w696611 (L := L) κ
  refine ⟨k', max (max w752463 cN) (max w229224 w335936), ?_⟩
  intro E hE ι _ _ m r a c s w388578 w400433 w989692 _ _ _ X W D hcard hr hFa hFc hFs hRs w886503 hX hW hD hXD
  have w494166 := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s w388578 w989692 X D hcard hr hFa hFs hRs
    w886503 hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) w388578 w989692 X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c w989692 w400433 D W hcard
    hcard hFs hFc hD hW
  have w083469 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have n746359 := hM E w083469 m a w388578 X hcard hFa (w673995 E X hX)
  have w253057 := hM E w083469 m (fun _ => s) w989692 D hcard hFs (w673995 E D hD)
  have w912468 := hM E w083469 m c w400433 W hcard hFc (w673995 E W hW)
  set A := E.w158919 a w388578 X with w948971
  set S := E.w158919 (fun _ => s) w989692 D with w677583
  set C := E.w158919 c w400433 W with w517777
  set K := k + κ + 5 with hK
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w598403 : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at w494166 hN'
  have hsq := w920300.w379801.w704844.w224839 E.S A S
  have w579870 : 0 ≤ dist (E.S.v040221 (A ⊞₂ S)) (E.S.v040221 A ⊞₂ E.S.v040221 S) := dist_nonneg
  have hd : dist (E.S.v040221 (A ⊞₂ S)) (E.S.v040221 A ⊞₂ E.S.v040221 S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra w533221
    have hcon := not_le.mp w533221
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have w365380 : w225675 (E.S.v040221 A) = w225675 A := w920300.w379801.w704844.w659298 E.S A
  have w810203 : w225675 (E.S.v040221 S) = w225675 S := w920300.w379801.w704844.w659298 E.S S
  have w373212 : w225675 (E.S.v040221 C) = w225675 C := w920300.w379801.w704844.w659298 E.S C
  have w046396 : w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) ≤ w225675 (E.S.v040221 A) + w225675 (E.S.v040221 S) := by
    have hb := w933315 (E.S.v040221 A) (E.S.v040221 S) 0 0
    rwa [w360789] at hb
  have hd' : dist (E.S.v040221 A ⊞₂ E.S.v040221 S) (E.S.v040221 (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have w399197 := w124423 (x := E.S.v040221 C) hd'
  have hsup := w828581 (E.S.v040221 C) (E.S.v040221 A) (E.S.v040221 S)
  rw [w044525 (E.S.v040221 C) (E.S.v040221 A), w044525 (E.S.v040221 C) (E.S.v040221 S)] at hsup
  rw [w044525 (E.S.v040221 C) (E.S.v040221 (A ⊞₂ S))] at w399197
  have w714000 : w530770 (E.S.v040221 C) (E.S.v040221 A ⊞₂ E.S.v040221 S) - 2 * (E.Z ^ K)⁻¹ *
      (w225675 (E.S.v040221 C) + 2 * w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) + 2 * (E.Z ^ K)⁻¹) ≤ w530770 (E.S.v040221 (A ⊞₂ S)) (E.S.v040221 C) :=
    w399197
  rw [w044525 (E.S.v040221 C) (E.S.v040221 A ⊞₂ E.S.v040221 S)] at w714000
  set t := (E.Z ^ k)⁻¹ with ht
  have w846707 : 0 < t := by positivity
  have w180398 : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have w216465 : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have w578897 : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have w019326 : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) w512847) 4
  have w081952 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w512847
  have w788522 : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have w765641 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have w867565 : w225675 (E.S.v040221 C) ≤ E.Z ^ (κ + 1) := by rw [w373212]; exact w912468
  have hny : w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) ≤ 2 * E.Z ^ (κ + 1) := by rw [w365380, w810203] at w046396; linarith
  have w143865 : 0 ≤ w225675 (E.S.v040221 C) := dist_nonneg
  have hy0 : 0 ≤ w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) := dist_nonneg
  have w032394 : 2 * (E.Z ^ K)⁻¹ * (w225675 (E.S.v040221 C) + 2 * w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have w134333 : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : w225675 (E.S.v040221 C) + 2 * w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have w138878 : 2 * (E.Z ^ K)⁻¹ * (w225675 (E.S.v040221 C) + 2 * w225675 (E.S.v040221 A ⊞₂ E.S.v040221 S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← w216465]; linarith
  rw [w578897] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left w019326 w846707.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left w081952 w846707.le
    nlinarith
  linarith

end w387129

end w920300.w541013

end
