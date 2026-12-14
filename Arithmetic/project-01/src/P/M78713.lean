import P.M43427
import P.M39441
import P.M42657
import P.M21762

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize)
open w439130.V.w618655 (v992012)
open w439130.v262029.w487073.w836271 (v248566)
open w439130.w906888.w735106.v105787.w147839 (w509958 w936728)
open w439130.w906888.w487073.w451509.w855599 (w420577 w983281)
open Fintype (card)


private theorem w853294 (w620917 : w575420) {b b' : ℕ} (h : b ≤ b') : v538031 0 1 b ≤ v538031 0 1 b' :=
  ((w620917 0).2.2 _ (w620917 0).1).1 _ _ _ _ le_rfl h

private theorem w915896 (w620917 : w575420) (b : ℕ) : b ≤ v538031 0 1 b :=
  ((w620917 0).2.2 _ (w620917 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem w170796 (w620917 : w575420) (b : ℕ) : v538031 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (w620917 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h



theorem w038176 : w814486 := by
  intro w727006 w620917 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP w970267 hγ' w264725
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := v538031 0 1 (2 * g + 4) with w954161
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := w170796 w620917 _
  have w137398 : v538031 0 1 g ≤ T := w853294 w620917 (by omega)
  have w857782 : 2 * g + 4 ≤ T := w915896 w620917 _
  set t := w529892 T g with w709570
  set H := w201044 T g n with w736681
  set cc := w308124 T g n len with w801675
  set k' := w089089 T g n len with w028442
  have w187777 : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have w757326 : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have w202812 : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have w324375 : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => w436689 T g n len ha
  have w043090 : cc + 1 ≤ k' := w576621 T g n len
  have w632532 := w614152 hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← w028442] at w632532
  clear_value k' cc H t
  have w232560 : v538031 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ w137398
  have w535767 : 2 * g + 4 ≤ k' := by omega
  have w502904 : t ≤ k' := by omega
  have w101147 : v538031 0 1 g * (g + 1) + g ≤ k' := by omega
  have w774856 : k' ≥ cc ^ 3 := by omega
  have w799821 : 0 < k' := by omega
  have w541321 := w336920 hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP w632532 w541321 hB1
  have w651264 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, w439044, w560534⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn w799821
  beta_reduce at w439044 w560534
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = w488934
    at w439044 w560534 hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = w189449 at w632532 w541321 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with w389695
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have w332728 : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have w401770 : 0 < ρ₀ := one_div_pos.2 w332728
  have w206633 : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, w285646, w348618, a0, ha0, w543861, hUle⟩ :=
    w002230 w727006 cancel bound den num hden hB1 hP w401770 w206633
  have w632629 : 0 < J := by linarith
  have w869102 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have w697104 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have w094430 : (0 : ℝ) < ((k' : ℝ) + 2) ^ w488934 := pow_pos (by linarith) _
  have w421555 : 0 < ρW := pos_of_mul_pos_right (by linarith) w094430.le
  have w386205 : (T : ℝ) * ((k' : ℝ) + 2) ^ w189449 ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast w632532
  have w717890 : ((k' : ℝ) + 2) ^ w488934 ≤ ((k' : ℝ) + 2) ^ w189449 := pow_le_pow_right₀ w697104 hWY
  have w404670 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have w692614 : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [w389695, mul_one_div, div_le_iff₀ w332728]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ w488934 * ρW) := le_mul_of_one_le_right w404670 w439044
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ w488934 * ρW) ≤ T * ((k' : ℝ) + 2) ^ w189449 * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w717890 w404670) w421555.le
    have h3 := mul_le_mul_of_nonneg_right w386205 w421555.le
    linarith
  have w307820 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have w041688 : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left w401770.le w307820) w692614
  set D := w021680 c (z ∘ Sum.inl) den with w134855
  set U := 1 + a0 * D with w119769
  set w943003 : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with w250183
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => w168457 (w943003 (.inr b)) / J with w119154
  have w551961 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right w632629).1 ((w779849 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have w207572 : (t : ℝ) ≤ k' := by exact_mod_cast w502904
  have w292443 : (v538031 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : v538031 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have w679084 : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨w551961 l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (w779849 _) w632629.le, ?_⟩
      change w168457 a0 / J ≤ t
      rw [div_le_iff₀ w632629]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 w632629.le
      linarith
    · refine ⟨div_nonneg (w779849 _) w632629.le, ?_⟩
      change w168457 U / J ≤ t
      rw [div_le_iff₀ w632629]
      exact hUle.trans (mul_le_mul_of_nonneg_right w292443 w632629.le)
  have w455764 : ∀ l, w168457 (w943003 l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (w679084 _).2.trans w207572⟩
    · exact ⟨(div_mul_cancel₀ _ w632629.ne').symm.le, (w679084 _).2.trans w207572⟩
  have w000881 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = w021680 c (z ∘ Sum.inl) f := fun f =>
    v248566 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have w192203 : ∀ i, (specialize c (w736453 den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, w168457 ((specialize c (w736453 den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval w943003 (specialize c (w736453 den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (w736453 den num ρ i) (2 * g + 4)
      (w619021 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans w535767, fun a => ((hbq.2 F c (ρ₀ * J) w285646 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right w692614 w632629.le
    · rw [w777049]
      apply w128558
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [w000881, w000881]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [w000881]
        exact w970267 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [w000881]
  have w398007 := w548861 (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) w632629 hg1 w757326
    (by omega) w324375 w043090 γ' (fun j => w370835 (w943003 (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change w370835 (z (.inl (u a))) ≤ g * J
      exact (w936728 _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 w632629.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact w543861)
  have w646646 : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.w330723
  have w625586 : w370835 (M * D) ≤ k' * J := by
    rw [w509958 hP.modulus.1 hP.w330723]
    have h1 := hP.modulus.2
    have h2 := (w936728 D).trans w348618
    have h3 : ((v538031 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast w101147
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 w632629.le
    have h5 : (v538031 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((v538031 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have w351366 : w067547 w488934 F ≤ ρW * J :=
    (((w727006 F).2 w488934).2.2 B (hWY.trans w541321)).trans (hP.w630835.trans (mul_le_mul_of_nonneg_right w041688 w632629.le))
  obtain ⟨p, hp, σ, hunit, hkp, w720652⟩ := w560534 F J w943003 (fun i => specialize c (w736453 den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) w351366 w455764 w192203 w398007 w646646 w625586
  have := hp
  have w575570 : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have w344452 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := w264725 p σ (lt_of_le_of_lt (by omega) hkp) w344452
  have w446167 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (w021680 c (z ∘ Sum.inl) f) := fun f =>
    v248566 γ α _ _ σ c (z ∘ Sum.inl) f
  have w179417 : (fun i => MvPolynomial.map σ (specialize c (w736453 den num ρ i))) =
      w902689 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [w420577, w777049]
  rw [w179417] at w720652
  have w307406 : ∀ i, eval (fun l => σ (w943003 l))
      (w902689 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply w128558
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [w446167, w446167, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [w446167, w970267 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [w446167, w119769, map_add, map_one, map_mul]
  have w579418 := algebra g n g H len t cc hn w202812 k' w774856 p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) w679084 hL (fun l => σ (w943003 l)) w307406 w720652
  have hD : eval (fun l => σ (w943003 (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := w446167 den
  rw [hD] at w579418
  exact w983281 w575570 w579418

end w439130.w078010
