module
public import P.M11848
public import P.M54125

@[expose] public section

noncomputable section
namespace w439130.v896959
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

theorem w523075 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : w300491 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (w199037 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (w317477 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [w317477, WittVector.coeff_mk]
  rw [w199037, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (w695311 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem v706051 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem w406886.w938749 {s m κ d t : ℕ} {h o : ℝ} {z : v574918 (w807948 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : w406886 d (w807948 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : w807948 d t * o ≤ h) (j : ℕ) :
    w868153 d (w807948 d t) s (w900349 s d t) m κ (fun x => w168457 (z x)) j + h ≤
      v387176 d s (w900349 s d t) m κ j * v023688 (Algebra.norm ℤ (z (w031609 (w807948 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have w485201 : (w807948 d t : ℝ) = 22 * w := by rw [hw, w807948]; push_cast; ring
    have el : (w900349 s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, w900349]; push_cast; ring
    have w333905 : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have w766643 : h = 22 * w * y := by rw [hy]; field_simp
    have w529526 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← w485201]
      exact hr
    have hy0 : 0 ≤ y := ho.trans w529526
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.w641148 v574918.v604374 (by simp)
    have h2 := fd.w641148 v574918.w277002 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [w485201, ← hy] at h3 h4
    have w727708 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [w485201, w333905, w727708] at h5
    have hT : (1 : ℝ) ≤ w355979 m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold w355979; positivity))
    have := w859023 (S := w168457 (z v574918.v604374) + w168457 (z v574918.w277002)) (a := w168457 (z v574918.v599770) + w168457 (z v574918.v641011))
      (N := v023688 (Algebra.norm ℤ (z v574918.v034202))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [w868153, v387176, w031609]
    rw [Nat.cast_mul, Nat.cast_sub (w735042 s d t), w485201, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.w641148 v574918.a (by simp)
    have h2 := fd.w641148 v574918.b (by simp)
    have h3 := fd.w641148 v574918.c (by simp)
    have h4 : (8 * d : ℝ) ≤ w807948 d t := by exact_mod_cast w458562 d t
    have := w953939 (κ := κ) (G := w354531 d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (w354531 d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast w948605 hd κ j) (by exact_mod_cast w094071 hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.w597550
    simp only [w868153, v387176, w031609]
    rw [Finset.sum_range_succ]
    exact this

theorem v569708 : w198344 := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ w995398 x h0 h1
  by_contra hcon
  have hL := w421693 F
  have hN := w293640 x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := w619629 d t
  have hr' : (2 : ℝ) ≤ w807948 d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * w351061.w647290 x +
      (w807948 d t * (cF d (w807948 d t) * w627752 F) + J₀ * w627752 F + Q * w627752 F + w627752 F) < w351061.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [w466947, w627752]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (w807948 d t) * w627752 F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have w116903 : 0 ≤ o := by rw [ho]; positivity
  have w451196 : (J₀ : ℝ) ≤ J₀ * w627752 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have w928854 : (Q : ℝ) ≤ Q * w627752 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have w632629 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ w807948 d t * o := mul_le_mul_of_nonneg_right hr' w116903
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * w351061.w647290 x := by positivity
  have hδ : w351061.w647290 x ≤ (1 - 1 / (t + 2)) * w351061.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (w807948 d t) w995398 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have w420040 : 1 ≤ h := by linarith
  have w954294 : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, w513829⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have w271607 : 0 < J := by linarith
  obtain ⟨w456038, w475049, w303567⟩ := w839044 s (w900349 s d t) m κ hd hr
  have w119288 : (50 * d : ℝ) ≤ w500368 d (w807948 d t) s (w900349 s d t) m κ := by exact_mod_cast w475049
  have w416359 : ∀ y, 0 ≤ w168457 (z y) / J := fun y => div_nonneg (w779849 _) w271607.le
  have w968726 : ∀ y, v023688 (Algebra.norm ℤ (z y)) ≤ d * w168457 (z y) := fun y => w995398 ▸ w047811 (z y)
  have w597550 : v023688 (Algebra.norm ℤ (z v574918.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show w168457 (z v574918.c) ≤ 2 * h by linarith [fd.w641148 v574918.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [w968726 v574918.c]
  have nm : v023688 (Algebra.norm ℤ (z v574918.m)) ≤ d * h :=
    (w968726 v574918.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, w729626, hkp, hσ, w225853⟩ := hO F w995398 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (w807948 d t) i)) (w031609 _) (v387176 d s (w900349 s d t) m κ)
    (fun y => w168457 (z y) / J) (w868153 d (w807948 d t) s (w900349 s d t) m κ fun y => w168457 (z y) / J)
    (Algebra.norm ℤ (z v574918.c) * Algebra.norm ℤ (z v574918.m)) (by linarith) (by change Q * w627752 F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ w271607.ne').ge, by
      rw [div_le_iff₀ w271607]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((w377874 hr i).1.trans w456038), fun a => by
      have := mul_le_mul_of_nonneg_left (w554188 (F := F) ((w377874 hr i).2 a)) w307765
      rw [coeff_map, eq_intCast]
      change Q * w168457 _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨w303567 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [w031609]; linarith
      | succ j => simp only [w031609]; linarith, w729463 hd _ _ _ _ _ w416359 j, by
      have h2 := fd.w938749 (s := s) (m := m) (κ := κ) hd w116903 (by linarith) j
      have h3 : 1 / (w500368 d (w807948 d t) s (w900349 s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) w271607]
        nlinarith
      rw [w910499 _ _ _ _ _ _ _ w271607, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 w271607.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((w291279 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (w900349 s d t) m κ d (w807948 d t) _ hc hd hr (w735042 s d t) le_rfl p hkp _ w416359
  have w884626 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (v574918 (w807948 d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => w317477 p (fun _ : v574918 (w807948 d t) × Fin d => m + 1) (w080701.w702044 p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => w317477 p (fun _ : v574918 (w807948 d t) × Fin d => m + 1) (w080701.w702044 p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [w884626] at w225853
  have hz := w225853 _ hmem
  have w916319 := v706051 (hσ (z v574918.c)) fun hdvd => w729626 (hdvd.mul_right _)
  have w204465 := v706051 (hσ (z v574918.m)) fun hdvd => w729626 (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, w523075] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (w916319 i)))
    (pow_ne_zero _ (pow_ne_zero _ (w204465 i)))) hz

end w439130.v896959
