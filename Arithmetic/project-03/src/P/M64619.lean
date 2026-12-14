module
public import P.M56968
public import P.M49556

public section
noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V.w618655 w439130.V.w618655.v477383
  w458500
open w439130.w966260.v542217 (w007973 v483322 pull)
open w439130.v896959 (w168457 w627752)
open Fintype (card)

theorem w256749 : w181098 := by
  rintro hH hT - G G' hL hW hS w790653 hK hA ι _ _ 𝒟 u g w438711 F _ _ w375690 J γ x τ w513829 w579418 hE hτ hγ w098827
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at w375690 hlt
  have w110546 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := w110546.trans w375690
  obtain ⟨t, w449538, w225853⟩ := hK ι 𝒟 g w438711
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, w789554, w225853⟩ := w225853 a
  obtain ⟨w648733, hgs⟩ : ∃ w648733 : ℕ, w648733 = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨w535527, w074345⟩ : ∃ w535527 : ℕ, w535527 = G w648733 + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 w535527 two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + w535527 with hN
  have w285842 : G N * bs ≤ G' g := by
    refine (w535567 hL.1 hg1 w375690 w449538 ha w789554 hgs hbs hB w074345 ?_).trans (hL.2 g)
    have h1 := w438711.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have w970660 : 1 ≤ w627752 F := (hH F).1
  have w045678 : ∀ y : 𝓞 F, 0 ≤ w168457 y := fun y => ((hH F).2 y y).2.2.2.1
  have w495959 : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, w244455, w005983⟩ := w217813 (bs := (bs : ℝ)) hρ w495959
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast w285842) w970660 w513829
  have w632629 : 0 < J := by linarith
  have w551961 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right w632629).mp ((w045678 (x l)).trans (hτ l).1)
  have w217721 : ∀ n : ℕ, n ≤ w535527 → ∀ r : ℝ, r ≤ n * J → r ≤ w535527 * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w632629.le)
  have w169809 : w168457 (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : v992012 g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (w951798 ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 w438711.w792418 Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 w632629.le))
    have e' : V.w021680 (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.w021680, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨w959335, w629826, w646646, w566835, w840199, w007637⟩ := w401970 hH hE w169809
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at w629826 w646646 w566835 w840199
  rw [← hd] at w840199 w007637
  have w517688 : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [w517688] at w840199
  have w905700 : w168457 w959335 ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have w898940 : w168457 U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := w200685 hH (x u) a
    have w681963 := w200685 hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      w632629.le)) (Nat.cast_nonneg (α := ℝ) a)
    have w262441 := mul_le_mul_of_nonneg_left (w566835 ▸ w840199) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![w959335, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![w168457 w959335 / J, v023688 M / J, w168457 U / J] :=
    ⟨_, rfl⟩
  obtain ⟨w142515, hγs⟩ : ∃ w142515 : ℝ, w142515 = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, w168457 (z l) ≤ τ' l * J ∧ τ' l ≤ w535527 := by
    have w157548 : ∀ (n : ℕ) (y : ℝ), n ≤ w535527 → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ w535527 :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y w632629.ne').ge, (div_le_iff₀ w632629).mpr (w217721 n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ w535527))⟩
    · fin_cases i
      · exact w157548 _ _ (by omega) w905700
      · simpa [w566835] using w157548 B (v023688 M) (by omega) w840199
      · exact w157548 _ _ (by omega) w898940
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (w627607 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ w535527 ∧
      (∀ m, w168457 ((map (Int.castRingHom (𝓞 F)) (w627607 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (w627607 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := w304494 (w790653 ι 𝒟 g w438711).2.1 w438711.w792418 u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (w345721 hq m).trans w005983
    · rw [hz, hU]
      exact w398737 _ _ u a e x w959335 _ (fun i => w579418 _ ⟨i, rfl⟩) w629826 q
  have w469632 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have w308160 : v023688 0 = 0 := by simp [v023688]
    rw [h0, w308160] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) w632629
    linarith
  have w949669 : ∀ j < 1, (fun _ => 1) j ≤ w535527 ∧ 0 ≤ (fun _ : ℕ => w142515) j ∧
      (fun _ : ℕ => w142515) j + 1 / (w535527 : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (v023688 (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have w285096 : τ' (.inr 1) = v023688 M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ w535527 by omega, ?_, ?_⟩
    · rw [hγs, w285096]
      have := w796135 M
      positivity
    · have w453528 : z (.inr 2) = U := by rw [hz]; rfl
      have w715728 : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [w453528, hU, map_mul, map_pow, map_pow, w715728, w341175 w469632 (pow_ne_zero _ w646646),
        w956097 w646646, le_div_iff₀ w632629, hγs, w285096]
      exact w362341 ha (by omega)          (by omega) w632629 hlt
  obtain ⟨p, hp, s, w729626, hkp, w728137, w532567⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (w627607 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => w142515) M w244455 h_size h_rel w949669 w646646 (w217721 _ (by omega) _ w840199)
  have w183722 : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    w181508 s w728137 _ (hM ▸ w729626)
  have w311937 : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact w511236 w729626
  have w084011 : ∀ i, w090242 (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [w962402, w579418 _ ⟨l, rfl⟩, map_zero]
    · rw [w962402]
      exact w983281 (w183722 i)
  have hY : ∀ i : Fin d, ∃ Y B' : w007973 (w080701.w702044 p) 2 ι,
      Y ∈ w271546 p _ _ τ (a * γ + t * g) ∧ Y ∈ w271546 p _ _ 1 k ∧ B' ∈ w271546 p _ _ 1 k ∧
      w899055 p _ 𝒟.E ^ e * (Y - w899055 p _ (X u) ^ a * B') ∈ w175660 p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, w261715, hP1, hR1, hP0, hPR⟩ := w098827 p (by omega) _ (w084011 i)
    exact w225853 p (w080701.w702044 p) (by omega) u τ g γ P R _ (fun l => ⟨w551961 l, (hτ l).2⟩) w261715 hP1
      hR1 hPR (w084011 i) hP0
  choose Y B' w881476 using hY
  have w458371 : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k w648733 (by omega)
    (w438711.w792418.1.trans (by omega)) w535527 (by omega) p (w080701.w702044 p) τ' (a * γ + t * g)
    (fun _ => w142515) Y B' (fun i => ⟨w458371 ▸ (w881476 i).1, (w881476 i).2.1, (w881476 i).2.2.1, (w881476 i).2.2.2.1⟩)
    (by rw [hγs])
  have w310284 : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => w317477 p (fun _ => 2) (w080701.w702044 p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (w627607 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => w317477 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (w080701.w702044 p) (l, q.2))
        (w627607 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := w532567 _ (by rw [w310284]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have w275348 := ((hT p (w080701.w702044 p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (w080701.w702044 p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, w523075, w275348]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have w926280 : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [w926280]
    exact w983281 (w311937                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (w881476 i).2.2.2.2

end w439130.w250134.w618655
