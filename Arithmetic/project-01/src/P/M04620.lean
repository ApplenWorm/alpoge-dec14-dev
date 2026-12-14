module

public import P.M03602

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893

private def v897773.w500531 {ι : Type} [DecidableEq ι] (V : v897773 ι)
    (D : MvPolynomial ι ℤ) : v897773 ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  w245440 := V.w245440.mul_right D

private theorem v897773.w957618 {ι : Type} [DecidableEq ι]
    {V : v897773 ι} (hV : V.v967289) (D : MvPolynomial ι ℤ) :
    (V.w500531 D).v967289 := by
  obtain ⟨d⟩ := hV
  exact ⟨⟨d.w719260, d.w030057, d.degree, d.degree_pos, d.leading, d.remainder, d.w108578,
    d.w768566, d.w271371, d.w035393, d.denominator, d.w131410,
    d.w374670, d.w674642, d.w534404, d.discriminant, d.w066564,
    d.w435420, d.w525668, d.w096180, d.w555777.mul_right D,
    d.w856439.mul_right D, d.w411171.mul_right D⟩⟩

private theorem w591950 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, w439130.v023688 (z l) ≤ B) :
    w439130.v023688 (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with w730890
  have w400209 : 1 ≤ E := Real.one_le_exp hB
  have w332046 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold w439130.v023688 at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have w295639 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (w332046 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ w400209 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (w295639 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w193190 : 1 ≤ E ^ D := one_le_pow₀ w400209
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold w439130.v023688
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, w730890, Real.log_exp]
        ring

private theorem w188585 {x : ℤ} {B : ℝ} (h : w439130.v023688 x ≤ B) :
    |(x : ℝ)| ≤ Real.exp B := by
  have hpos : 0 < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (Real.log (max 1 |(x : ℝ)|)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem w291279 (x y : ℤ) : w439130.v023688 (x * y) ≤ w439130.v023688 x + w439130.v023688 y := by
  unfold w439130.v023688
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem w235780 {ι : Type} [Fintype ι] (c z : ι → ℤ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : ∀ l, |(c l : ℝ)| ≤ A) (hz : ∀ l, w439130.v023688 (z l) ≤ B) :
    w439130.v023688 (∑ l, c l * z l) ≤ B + Real.log (1 + Fintype.card ι * A) := by
  set E := Real.exp B with hE
  have w400209 : 1 ≤ E := Real.one_le_exp hB
  have habs : |((∑ l, c l * z l : ℤ) : ℝ)| ≤ Fintype.card ι * A * E := by
    push_cast
    calc |∑ l, (c l : ℝ) * z l| ≤ ∑ l, |(c l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, A * E := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hc l) (w188585 (hz l)) (abs_nonneg _) hA
      _ = Fintype.card ι * A * E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w970366 : 0 ≤ (Fintype.card ι : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
  have hmax : max 1 |((∑ l, c l * z l : ℤ) : ℝ)| ≤ (1 + Fintype.card ι * A) * E :=
    max_le (by nlinarith) (by nlinarith)
  unfold w439130.v023688
  calc Real.log (max 1 |((∑ l, c l * z l : ℤ) : ℝ)|)
        ≤ Real.log ((1 + Fintype.card ι * A) * E) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = B + Real.log (1 + Fintype.card ι * A) := by
        rw [Real.log_mul (by positivity) (by positivity), hE, Real.log_exp]; ring

private theorem w797177 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {d : ℕ}
    (hd : F.totalDegree ≤ d) : F.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ F.support, ∀ i, m i ≤ d := fun m hm i =>
    (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree F i).trans hd)
  calc F.support.card ≤ (Finset.univ : Finset (σ → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn (fun m i => ⟨min (m i) d, by omega⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    _ = (d + 1) ^ Fintype.card σ := by simp
  intro m hm m' hm' h
  ext i
  have hi := congrArg (fun f : σ → Fin (d + 1) => ((f i : Fin (d + 1)) : ℕ)) h
  simp only at hi
  have h1 := hle m (Finset.mem_coe.1 hm) i
  have h2 := hle m' (Finset.mem_coe.1 hm') i
  omega

private theorem w171177 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {s : ℕ}
    (hσ : Fintype.card σ ≤ s) (hd : F.totalDegree ≤ s) (hc : ∀ a, |F.coeff a| ≤ s) :
    ∑ m ∈ F.support, |F.coeff m| ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
  calc ∑ m ∈ F.support, |F.coeff m| ≤ F.support.card • (s : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ => hc m
    _ ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]
      have h1 := w797177 F hd
      have h2 : (s + 1) ^ Fintype.card σ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hσ
      have h3 : F.support.card * s ≤ (s + 1) ^ s * s := Nat.mul_le_mul_right _ (h1.trans h2)
      exact_mod_cast h3

private theorem w755980 {σ : Type} (F G : MvPolynomial σ ℤ) {B : ℤ}
    (hG : ∀ c, |G.coeff c| ≤ B) (a : σ →₀ ℕ) :
    |(F * G).coeff a| ≤ (∑ m ∈ F.support, |F.coeff m|) * B := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG 0)
  conv_lhs => rw [F.as_sum, Finset.sum_mul, coeff_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [coeff_monomial_mul']
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hB

private theorem w364271 {ι : Type} (D : MvPolynomial ι ℤ) {B : ℤ}
    (hD : ∀ a, |D.coeff a| ≤ B) (hB : 0 ≤ B) (a : Option ι →₀ ℕ) :
    |(rename some D).coeff a| ≤ B := by
  classical
  by_cases h : ∃ u : ι →₀ ℕ, u.mapDomain some = a
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain some (Option.some_injective ι)]
    exact hD u
  · rw [coeff_rename_eq_zero some D a fun u hu => (h ⟨u, hu⟩).elim, abs_zero]
    exact hB

private theorem w542579 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem w980417 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : w300491 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem w579604 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : v129527 K dep} (hF : F ∈ w271546 p dep K ω γ) :
    F ∈ w271546 p dep K ω γ' := by
  rw [w271546, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show v957260 p ω m ≤ γ from hF hm).trans h

private theorem w559757 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : v973332 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (w317477 p (fun _ : ι => 2) K l).coeff 0 = (X v : v129527 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [w317477, WittVector.coeff_mk]⟩

private theorem w523075 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : w300491 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (w199037 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, w573381, hu⟩ := w559757 (p := p) (K := K) l
  rw [w199037, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, w573381]

private def w661450 {ι : Type} (v : v973332 (fun _ : ι => 2)) : v973332 (fun _ : Option ι => 2) :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem w607342 {ι : Type} : Function.Injective (w661450 (ι := ι)) := by
  intro v w h
  have h1 := congrArg (fun x : v973332 (fun _ : Option ι => 2) => x.1) h
  simp only [w661450, Prod.mk.injEq, Option.some.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

private theorem w890238 {p : ℕ} {ι K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (x : w300491 p (Option ι) S) (P : v129527 K (fun _ : ι => 2)) :
    ev K (fun _ : Option ι => 2) x (rename w661450 P) =
      ev K (fun _ : ι => 2) (fun l => x (some l)) P := by
  rw [ev, ev, aeval_rename]
  rfl

private theorem w624123 {p : ℕ} {ι K : Type} [CommRing K] {ω : ι → ℝ}
    {ω' : Option ι → ℝ} (hω : ∀ l, ω' (some l) = ω l) {γ : ℝ} {P : v129527 K (fun _ : ι => 2)}
    (hP : P ∈ w271546 p _ K ω γ) : rename w661450 P ∈ w271546 p (fun _ : Option ι => 2) K ω' γ := by
  classical
  rw [w271546, mem_restrictSupport_iff] at hP ⊢
  intro m hm
  rw [Finset.mem_coe, support_rename_of_injective w607342] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have h : v957260 p ω m₀ ≤ γ := hP (Finset.mem_coe.mpr hm₀)
  change v957260 p ω' (Finsupp.mapDomain w661450 m₀) ≤ γ
  convert h using 1
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun v _ => ?_
    change _ • (ω' (some v.1.1) * _) = _
    rw [hω]
    rfl
  · intro v
    simp
  · intro v a b
    simp [add_smul]

private def w900253 (s' : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + s' N + (s' N + 1) ^ s' N * s' N * (N + 1)

private theorem w008219 {J₀ : ℕ → ℕ → ℕ} {m s' : ℕ → ℕ} (hL : w267998 J₀)
    (hS : w485539 m s') :
    w649690 (fun N n => J₀ (w900253 s' N) n + 8 * (N * s' N + 1)) := by
  intro ι κ _ _ _ ρ D N k n hρ w797783 w995715 w532320 w844260 J z τ u γ M w513829 hz w970267 hzu hγ hM w696391 w840199 H
  classical
  have hJ' : (((J₀ (w900253 s' N) n + 8 * (N * s' N + 1) : ℕ)) : ℝ) ≤ J := w513829
  push_cast at hJ'
  obtain ⟨V, c, hV, w552039, w820068⟩ := hS ι κ ρ N hρ
  obtain ⟨t, w711638, w409821⟩ := w820068 ℚ (fun l => (z l : ℚ)) fun j => by
    rw [w542579, w970267 j, Int.cast_zero]
  set ζ : Option ι → ℤ := fun o => o.elim (∑ l, c t l * z l) z with hζ
  have w167635 : ∀ F : MvPolynomial (Option ι) ℤ,
      aeval (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) F = ((eval ζ F : ℤ) : ℚ) := by
    intro F
    have w990265 : (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) = fun o => ((ζ o : ℤ) : ℚ) := by
      funext o
      cases o <;> simp [hζ]
    rw [w990265]
    exact w542579 ζ F
  have heq : ∀ i, eval ζ ((V t).eqn i) = 0 := by
    intro i
    have h := w711638 i
    simp only [w167635] at h
    exact_mod_cast h
  have hΔ : eval ζ (V t).Δ ≠ 0 := by
    intro h0
    apply w409821
    simp only [w167635, h0, Int.cast_zero]
  obtain ⟨hprim, ⟨w970408, heqs, w779334, w053688⟩, hc⟩ := hV t
  set s := s' N with hs
  set A := (s + 1) ^ s * s with hA
  set V' := (V t).w500531 (rename some D) with hV'
  set k' := k + s + A with hk'
  set M' := M * eval ζ (V t).Δ with hM'
  set τ' : Option ι → ℝ := fun o => o.elim (1 / 4) τ with hτ'
  have w677583 : w900253 s' N = N + s + A * (N + 1) := rfl
  have hA1 : A ≤ A * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hA2 : A * N ≤ A * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  have hsS : s ≤ w900253 s' N := by rw [w677583]; omega
  have w547084 : k' ≤ w900253 s' N := by rw [w677583]; omega
  have w806240 : s + N ≤ w900253 s' N := by rw [w677583]; omega
  have w579337 : A * N ≤ w900253 s' N := by rw [w677583]; omega
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hJ₀ : (J₀ (w900253 s' N) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((N : ℝ) * s + 1) := by positivity
    linarith
  have w011952 : 8 * ((N : ℝ) * s + 1) ≤ J := by
    have : (0 : ℝ) ≤ J₀ (w900253 s' N) n := Nat.cast_nonneg _
    linarith
  have w679712 : (0 : ℝ) ≤ N * s := mul_nonneg w595136 hs0
  have hJ1 : 1 ≤ J := by linarith
  have w632629 : 0 ≤ J := by linarith
  have hzJ : ∀ l, w439130.v023688 (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 w632629
    linarith [(hz l).1]
  have w745081 : w439130.v023688 (∑ l, c t l * z l) ≤ 1 / 4 * J := by
    have h := w235780 (c t) z (A := s) (B := J / 8) hs0 (by linarith)
      (fun l => by have := hc l; exact_mod_cast this) hzJ
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hρ.1
    have hcs : (Fintype.card ι : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hcard hs0
    have w463900 : Real.log (1 + Fintype.card ι * s) ≤ Fintype.card ι * s := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + Fintype.card ι * s by positivity)
      linarith
    linarith
  have w021973 : ∀ o, w439130.v023688 (ζ o) ≤ τ' o * J ∧ 0 ≤ τ' o ∧ τ' o ≤ 1 / 4 := by
    intro o
    cases o with
    | none => exact ⟨w745081, show (0 : ℝ) ≤ 1 / 4 by norm_num, le_rfl⟩
    | some l => exact ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  have w964087 : ∀ o, w439130.v023688 (ζ o) ≤ J / 4 := fun o => by
    obtain ⟨h1, -, h3⟩ := w021973 o
    have := mul_le_mul_of_nonneg_right h3 w632629
    linarith
  have w069701 := w171177 (V t).Δ w970408 w779334 w053688
  have w759132 : V'.w016848 (w900253 s' N) := by
    refine ⟨w970408.trans hsS, fun i => ⟨(heqs i).1.trans hsS,
      fun a => ((heqs i).2 a).trans (by exact_mod_cast hsS)⟩, ?_, ?_⟩
    · calc ((V t).Δ * rename some D).totalDegree
          ≤ (V t).Δ.totalDegree + (rename some D).totalDegree := totalDegree_mul _ _
        _ ≤ s + N := add_le_add w779334 ((totalDegree_rename_le _ _).trans w797783)
        _ ≤ _ := w806240
    · intro a
      calc |((V t).Δ * rename some D).coeff a|
          ≤ (∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m|) * N :=
            w755980 _ _ (w364271 D w995715 (Nat.cast_nonneg _)) a
        _ ≤ (A : ℤ) * N := mul_le_mul_of_nonneg_right w069701 (Nat.cast_nonneg _)
        _ ≤ w900253 s' N := by exact_mod_cast w579337
  have w714124 : w439130.v023688 (eval ζ (V t).Δ) ≤ (s + A) * J := by
    have h := w591950 (V t).Δ ζ (J / 4) (by linarith) w964087
    have w591984 : ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| ≤ A := by
      have : ((∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) := by
        exact_mod_cast w069701
      push_cast at this
      exact this
    have h0 : 0 ≤ ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have w463900 : Real.log (1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)|) ≤ A := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| by linarith)
      linarith
    have w795580 : ((V t).Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast w779334
    have e1 : ((V t).Δ.totalDegree : ℝ) * (J / 4) ≤ s * (J / 4) :=
      mul_le_mul_of_nonneg_right w795580 (by linarith)
    have e2 : (s : ℝ) * (J / 4) ≤ s * J := mul_le_mul_of_nonneg_left (by linarith) hs0
    have w694113 : (A : ℝ) ≤ A * J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
    nlinarith
  have w655933 : (k' : ℝ) = k + s + A := by rw [hk']; push_cast; ring
  have w951294 : w439130.v023688 M' ≤ (k' : ℝ) * J := by
    have := w291279 M (eval ζ (V t).Δ)
    rw [w655933]
    nlinarith
  have w759163 : M' ≠ 0 := mul_ne_zero hM hΔ
  have hdvd : eval ζ V'.Δ ∣ M' := by
    change eval ζ ((V t).Δ * rename some D) ∣ M * eval ζ (V t).Δ
    rw [eval_mul, eval_rename, mul_comm M]
    exact mul_dvd_mul_left _ w696391
  have key := hL (Option ι) V' (w900253 s' N) k' n
    (v897773.w957618 hprim _) w759132 (by omega) w547084 J ζ τ' (some u) γ M'
    hJ₀ w021973 heq hzu hγ w759163 hdvd w951294 ?_
  · exact key
  intro p _ hp w625033
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have w729626 : ¬ (p : ℤ) ∣ M := fun h => w625033 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, w261715, hPz, hPR⟩ := H p hkp w729626
  have w058584 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨rename w661450 P, rename w661450 R,
    w624123 (fun _ => rfl) (w579604 w058584 hP1),
    w624123 (fun _ => rfl) (w579604 w058584 hR1),
    w624123 (fun _ => rfl) w261715, ?_, ?_⟩
  · rw [w890238]
    exact hPz
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  obtain ⟨w964064, hxu⟩ := hx
  have w362108 : IsUnit ((aeval x ((V t).Δ * rename some D)).coeff 0) := hxu
  have w247915 : aeval x (V t).Δ ≠ 0 := by
    intro h0
    have := w980417 (dvd_mul_right (V t).Δ _) x w362108
    rw [h0, WittVector.zero_coeff] at this
    exact not_isUnit_zero this
  have w252782 : IsUnit ((aeval (fun l => x (some l)) D).coeff 0) := by
    have := w980417 (dvd_mul_left (rename some D) (V t).Δ) x w362108
    rw [aeval_rename] at this
    exact this
  have w992962 : ∀ j, aeval (fun l => x (some l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range (V t).eqn) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (w964064 i))
    have h0 : aeval x ((V t).Δ * rename some (ρ j)) = 0 := RingHom.mem_ker.mp (hle (w552039 t j))
    rw [map_mul, aeval_rename] at h0
    exact (mul_eq_zero.mp h0).resolve_left w247915
  have w759487 := hPR S (fun l => x (some l)) w992962 w252782
  rw [w890238, map_mul, w523075, w890238, w759487, map_mul, w523075]

theorem w612583 : w266887 := by
  rintro ⟨J₀, w034396, hL⟩ ⟨m, s', -, w880690, hS⟩
  refine ⟨fun N n => J₀ (w900253 s' N) n + 8 * (N * s' N + 1), ?_, w008219 hL hS⟩
  have w081924 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have w462571 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hsucc : Computable fun N : ℕ => N + 1 := w081924.comp Computable.id (Computable.const 1)
  have h1 : Computable fun N => N + s' N := w081924.comp Computable.id w880690
  have h2 : Computable fun N => (s' N + 1) ^ s' N := w462571.comp (hsucc.comp w880690) w880690
  have h3 : Computable fun N => (s' N + 1) ^ s' N * s' N * (N + 1) :=
    hmul.comp (hmul.comp h2 w880690) hsucc
  have hsize : Computable (w900253 s') := w081924.comp h1 h3
  have h4 : Computable fun N => 8 * (N * s' N + 1) :=
    hmul.comp (Computable.const 8) (hsucc.comp (hmul.comp Computable.id w880690))
  exact w081924.comp (w034396.comp (hsize.comp Computable.fst) Computable.snd) (h4.comp Computable.fst)

end w439130.w611278
