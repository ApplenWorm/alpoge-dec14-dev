module

public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
open Finset

private def w461154 {M A B : Type} [CommSemiring A] [CommSemiring B] (F : A → B) (q : MvPolynomial M A) :
    MvPolynomial M B :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (F (q.coeff β))

private lemma w082641 {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B} (hF : F 0 = 0)
    (q : MvPolynomial M A) (β : M →₀ ℕ) : (w461154 F q).coeff β = F (q.coeff β) := by
  classical
  rw [w461154, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hF]

private lemma w082284 {M A : Type} [CommSemiring A] (q : MvPolynomial M A) (i : M) (e : ℕ)
    (β : M →₀ ℕ) : (MvPolynomial.X i ^ e * q).coeff β =
      if Finsupp.single i e ≤ β then q.coeff (β - Finsupp.single i e) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]

private lemma w957324 {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B}
    (hF : F 0 = 0) (q : MvPolynomial M A) (i : M) (e : ℕ) (β : M →₀ ℕ) :
    (MvPolynomial.X i ^ e * w461154 F q).coeff β = F ((MvPolynomial.X i ^ e * q).coeff β) := by
  rw [w082284, w082284]
  split_ifs
  · exact w082641 hF _ _
  · exact hF.symm

section w262670
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P} (𝒪 : w262670 Y)

private def w537504 (q : 𝓑.v185394 ⊕ ι) (f : Y.E) (s : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt q), 𝒪.w488423 q ⟨f, h⟩ = s

private def v393700 (q : 𝓑.v185394 ⊕ ι) (f : Y.E) : PowerSeries P.L := PowerSeries.mk fun t => 𝒪.coeff q t f

variable {𝒪} {q : 𝓑.v185394 ⊕ ι} {f g : Y.E} {s u : PowerSeries P.L}

private lemma w451047 (h : f ∈ 𝒪.O (𝒪.pt q)) : w537504 𝒪 q f (v393700 𝒪 q f) := by
  refine ⟨h, PowerSeries.ext fun t => ?_⟩
  simp [v393700, w262670.coeff, h]

private lemma w537504.v509008 (h : w537504 𝒪 q f s) : f ∈ 𝒪.O (𝒪.pt q) := h.1

private lemma w537504.coeff (h : w537504 𝒪 q f s) (t : ℕ) : 𝒪.coeff q t f = PowerSeries.coeff t s := by
  obtain ⟨hf, rfl⟩ := h
  simp [w262670.coeff, hf]

private lemma w537504.v633342 (h : w537504 𝒪 q f s) (h' : w537504 𝒪 q f u) : s = u := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hf', rfl⟩ := h'
  rfl

private lemma w537504.add (h : w537504 𝒪 q f s) (h' : w537504 𝒪 q g u) : w537504 𝒪 q (f + g) (s + u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨add_mem hf hg, by rw [← map_add]; rfl⟩

private lemma w537504.v121055 (h : w537504 𝒪 q f s) (h' : w537504 𝒪 q g u) : w537504 𝒪 q (f - g) (s - u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨sub_mem hf hg, by rw [← map_sub]; rfl⟩

private lemma w537504.mul (h : w537504 𝒪 q f s) (h' : w537504 𝒪 q g u) : w537504 𝒪 q (f * g) (s * u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨mul_mem hf hg, by rw [← map_mul]; rfl⟩

private lemma w537504.smul (c : P.L) (h : w537504 𝒪 q f s) : w537504 𝒪 q (c • f) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hf c, by rw [← map_smul]; rfl⟩

private lemma w537504.pow (h : w537504 𝒪 q f s) (n : ℕ) : w537504 𝒪 q (f ^ n) (s ^ n) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨pow_mem hf n, by rw [← map_pow]; rfl⟩

private lemma w004677 (c : P.L) : w537504 𝒪 q (algebraMap P.L Y.E c) (PowerSeries.C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, by
    rw [show (⟨algebraMap P.L Y.E c, _⟩ : 𝒪.O (𝒪.pt q)) = algebraMap P.L _ c from rfl, AlgHom.commutes]; rfl⟩

private lemma w219873 : w537504 𝒪 q 0 0 := by
  simpa using w004677 (𝒪 := 𝒪) (q := q) 0

private lemma w961129 {A : Type} (S : Finset A) (F : A → Y.E) (G : A → PowerSeries P.L)
    (h : ∀ a ∈ S, w537504 𝒪 q (F a) (G a)) : w537504 𝒪 q (∑ a ∈ S, F a) (∑ a ∈ S, G a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w219873
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma w042270 : w537504 𝒪 q (Y.v901826 q) PowerSeries.X := ⟨𝒪.w486123 q, 𝒪.w090390 q⟩

private lemma w551149 (t : ℕ) : 𝒪.coeff q t 0 = 0 := by
  rw [w219873.coeff, map_zero]

private lemma w215727 (c : ℚ) (y : Y.E) : c • y = (c : P.L) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

end w262670

private lemma w900144 {A : Type} [AddCommMonoid A] (G : ℕ → A) (k m n : ℕ) (hn : m < n) :
    ∑ j ∈ range n, (if k + 1 + j ≤ m then G (k + 1 + j) else 0) =
      ∑ a ∈ range (m + 1), if k + 1 ≤ a then G a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (range n).filter (fun j => k + 1 + j ≤ m) = range (m + 1 - (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range (m + 1)).filter (fun a => k + 1 ≤ a) = Ico (k + 1) (m + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

private lemma w251240 {L : Type} [Field L] (T : ℕ → PowerSeries L) (m t : ℕ) :
    PowerSeries.coeff t (∑ a ∈ range (m + 1), ((a.factorial : L)⁻¹) • (PowerSeries.X ^ (m - a) * T a)) =
      ∑ a ∈ range (m + 1),
        (a.factorial : L)⁻¹ * if m - a ≤ t then PowerSeries.coeff (t - (m - a)) (T a) else 0 := by
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]

private lemma w252833 {M L : Type} [CommSemiring L] (q : MvPolynomial M L) (a : L) (β : M →₀ ℕ) :
    (q * MvPolynomial.C a).coeff β = q.coeff β * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma w609565 {M L : Type} [Field L] [CharZero L] (Φ : PowerSeries (MvPolynomial M L)) (i : M)
    (e m : ℕ) (β : M →₀ ℕ) : (PowerSeries.coeff m (Φ * w827274 (MvPolynomial.X i) e)).coeff β =
      if e ≤ m then (e.factorial : L)⁻¹ * (MvPolynomial.X i ^ e * PowerSeries.coeff (m - e) Φ).coeff β else 0 := by
  rw [w827274, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [PowerSeries.coeff_mul_C, mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, Rat.smul_def]
    push_cast
    rfl
  · simp

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι M : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P} {𝒪 : w262670 Y}

private lemma w742380 (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (i : M) (w : Y.E)
    (h : ψ = w968657 (MvPolynomial.X i * MvPolynomial.C w) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    (PowerSeries.coeff m ψ).coeff β = ∑ a ∈ range (m + 1),
      ((a.factorial : ℚ)⁻¹) • (w ^ a * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w968657, PowerSeries.coeff_mk, smul_mul_assoc, MvPolynomial.coeff_smul, mul_pow, ← MvPolynomial.C_pow,
    mul_comm (MvPolynomial.X i ^ a), mul_assoc, MvPolynomial.coeff_C_mul]

private lemma w956066 (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (q : 𝓑.v185394 ⊕ ι) (i : M)
    (w943557 : ∀ m β, (PowerSeries.coeff m Ξ).coeff β ∈ 𝒪.O (𝒪.pt q))
    (h : ψ = w968657 (MvPolynomial.X i * MvPolynomial.C (Y.v901826 q)⁻¹) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    w537504 𝒪 q (Y.v901826 q ^ m * (PowerSeries.coeff m ψ).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        v393700 𝒪 q ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β))) := by
  rw [w742380 ψ Ξ i _ h, Finset.mul_sum]
  refine w961129 _ _ _ fun a ha => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hmem : (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β ∈ 𝒪.O (𝒪.pt q) := by
    rw [w082284]
    split_ifs
    exacts [w943557 _ _, zero_mem _]
  have e : Y.v901826 q ^ m * (((a.factorial : ℚ)⁻¹) • ((Y.v901826 q)⁻¹ ^ a *
      (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β)) = ((a.factorial : P.L)⁻¹) •
        (Y.v901826 q ^ (m - a) * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
    rw [w215727, mul_smul_comm, pow_sub₀ _ (𝒪.w405222 q) ha', inv_pow, mul_assoc]
    push_cast
    rfl
  rw [e]
  exact ((w042270.pow _).mul (w451047 hmem)).smul _

end Expansion

section w710782
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} {Y : v938478 P}

private def w368966 (𝒪 : w262670 Y) (l : ι) (m n : ℕ) (f : Y.E) : P.L :=
  if n < m then 𝒪.coeff (.inr l) (m - 1 - n) (Y.v901826 (.inr l) ^ m * f) else 0

open Classical in
private def w578820 (𝒪 : w262670 Y) (I : Finset ι) (m : ℕ) (f : Y.E) : P.L :=
  if h : f ≠ 0 ∧ ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, w368966 𝒪 l m n f • Y.v798554 l n
  then h.2.choose else 0

variable {𝒪 : w262670 Y}

private lemma w558298 (l : ι) (m n : ℕ) : w368966 𝒪 l m n 0 = 0 := by
  simp [w368966, w551149]

private lemma w817992 (I : Finset ι) (m : ℕ) : w578820 𝒪 I m 0 = 0 := by
  simp [w578820]

private lemma w779562 (I : Finset ι) (m : ℕ) (f : Y.E)
    (h : ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, w368966 𝒪 l m n f • Y.v798554 l n) :
    f = algebraMap P.L Y.E (w578820 𝒪 I m f) +
      ∑ l ∈ I, ∑ n ∈ range m, w368966 𝒪 l m n f • Y.v798554 l n := by
  by_cases hf : f = 0
  · subst hf
    simp [w817992, w558298]
  · rw [w578820, dif_pos ⟨hf, h⟩]
    exact h.choose_spec

end w710782


theorem w207458 : w437282 := by
  intro w717890 w638418 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  classical
  obtain ⟨hoff, hq, hx⟩ := w638418 k K 𝓑 ι M P Y 𝒪 p
  obtain ⟨hrp, -, -, w477261⟩ := w717890 k K 𝓑 ι P Y 𝒪
  choose Ξ w319505 w943557 using hx
  have hS : ∀ i m β, w537504 𝒪 (.inr (p i)) (Y.v901826 (.inr (p i)) ^ m * (PowerSeries.coeff m (Y.w767877 p)).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        v393700 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) :=
    fun i m β => w956066 _ _ _ i (w319505 i) (w943557 i) m β
  have w354342 : ∀ m β, (PowerSeries.coeff m (Y.w767877 p)).coeff β =
      algebraMap P.L Y.E (w578820 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.w767877 p)).coeff β)) +
        ∑ l, ∑ n ∈ range m, w368966 𝒪 (p l) m n ((PowerSeries.coeff m (Y.w767877 p)).coeff β) •
          Y.v798554 (p l) n := by
    intro m β
    have := w779562 (𝒪 := 𝒪) (univ.map p) m ((PowerSeries.coeff m (Y.w767877 p)).coeff β) ?_
    · rwa [sum_map] at this
    obtain ⟨c, hc⟩ := w477261 (univ.map p) m _
      (fun v w573381 => hoff m β v (fun j h => w573381 ⟨_, h.symm⟩) (fun i h => w573381 ⟨_, h.symm⟩)) (hq m β)
      (fun i hi => hoff m β _ (fun j h => by simpa using 𝒪.pt.injective h)
        (fun i' h => hi (by rw [Sum.inr.inj (𝒪.pt.injective h)]; exact mem_map_of_mem _ (mem_univ _))))
      (fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.mp hi; exact (hS i' m β).v509008)
    refine ⟨c, hc.trans ?_⟩
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun n hn => ?_
    simp [w368966, mem_range.mp hn]
  obtain ⟨κ, hκ⟩ : ∃ κ : PowerSeries (MvPolynomial M P.L), ∀ m β, (PowerSeries.coeff m κ).coeff β =
      w578820 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.w767877 p)).coeff β) :=
    ⟨PowerSeries.mk fun m => w461154 (w578820 𝒪 (univ.map p) m) (PowerSeries.coeff m (Y.w767877 p)),
      fun m β => by rw [PowerSeries.coeff_mk, w082641 (w817992 _ _)]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ l n m β,
      (PowerSeries.coeff m (γ l n)).coeff β = w368966 𝒪 (p l) m n ((PowerSeries.coeff m (Y.w767877 p)).coeff β) :=
    ⟨fun l n => PowerSeries.mk fun m => w461154 (w368966 𝒪 (p l) m n) (PowerSeries.coeff m (Y.w767877 p)),
      fun l n m β => by rw [PowerSeries.coeff_mk, w082641 (w558298 _ _ _)]⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ i j m e β,
      (MvPolynomial.X i ^ e * PowerSeries.coeff m (χ i j)).coeff β =
        𝒪.coeff (.inr (p i)) j ((MvPolynomial.X i ^ e * PowerSeries.coeff m (Ξ i)).coeff β) :=
    ⟨fun i j => PowerSeries.mk fun m => w461154 (𝒪.coeff (.inr (p i)) j) (PowerSeries.coeff m (Ξ i)),
      fun i j m e β => by rw [PowerSeries.coeff_mk, w957324 (w551149 _)]⟩
  refine ⟨κ, γ, χ, ⟨fun l n => ?_, fun m β => ?_⟩, ⟨?_, fun n i k => ?_, fun n i j => ?_⟩⟩
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    ext β
    rw [hγ, w368966, if_neg (by omega)]
    simp
  · simp only [hκ, hγ]
    exact w354342 m β
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.coeff 0 (Y.w767877 p) = 1 := by simp [v938478.w767877, v224228]
    have hc : w578820 𝒪 (univ.map p) 0 1 = 1 := by
      have h1 := w779562 (𝒪 := 𝒪) (univ.map p) 0 1 ⟨1, by simp⟩
      simp only [range_zero, sum_empty, sum_const_zero, add_zero] at h1
      exact (algebraMap P.L Y.E).injective (by rw [← h1, map_one])
    ext β
    rw [hκ, h0, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hc
    · exact w817992 _ _
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    rw [hγ, map_sum, MvPolynomial.coeff_sum]
    simp only [w609565, hχ]
    refine Eq.trans ?_ ((w900144 (fun a => ((a.factorial : P.L)⁻¹) * 𝒪.coeff (.inr (p i)) (a - (k + 1))
      ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β)) k m n hm).symm.trans
        (sum_congr rfl fun j _ => by simp only [Nat.add_sub_cancel_left]))
    unfold w368966
    split_ifs with w815056
    · rw [(hS i m β).coeff, w251240]
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      split_ifs with h1 h2 h2
      · rw [v393700, PowerSeries.coeff_mk, show m - 1 - k - (m - a) = a - (k + 1) by omega]
      · omega
      · omega
      · simp
    · exact (sum_eq_zero fun a ha => if_neg (by have := mem_range.mp ha; omega)).symm
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    have w020744 : ((PowerSeries.coeff m) (if j = 0 then κ else 0)).coeff β =
        if j = 0 then w578820 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.w767877 p)).coeff β) else 0 := by
      split_ifs
      · exact hκ m β
      · simp
    rw [map_add, MvPolynomial.coeff_add, w020744, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, PowerSeries.coeff_mul_C, w252833, hγ, w609565, hχ]
    set f := (PowerSeries.coeff m (Y.w767877 p)).coeff β with w388461
    set c := w578820 𝒪 (univ.map p) m f with w839225
    set z := Y.v901826 (.inr (p i)) with w080598
    have hG : ∀ l k, k ∉ range m → w368966 𝒪 (p l) m k f = 0 := fun l k hk => by
      rw [w368966, if_neg (by simpa using hk)]
    have hsub : range m ⊆ range n := fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hm.le)
    have hsum : ∀ l, ∑ k ∈ range n, w368966 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
        (Y.w178487 (p l) k (p i)) = ∑ k ∈ range m, w368966 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
          (Y.w178487 (p l) k (p i)) := fun l =>
      (sum_subset hsub fun k _ hk => by rw [hG l k hk, zero_mul]).symm
    simp only [hsum]
    rw [← sum_filter, show (range n).filter (fun e => e ≤ m) = range (m + 1) by
      ext e; simp only [mem_filter, mem_range]; omega]
    have hg := (w004677 (𝒪 := 𝒪) (q := .inr (p i)) c).add (w961129 univ
      (fun l => ∑ k ∈ range m, w368966 𝒪 (p l) m k f • Y.w178487 (p l) k (p i)) _
      fun l _ => w961129 _ _ _ fun k _ => (w451047 (hrp _ _ _)).smul (w368966 𝒪 (p l) m k f))
    have hgf : algebraMap P.L Y.E c + ∑ l, ∑ k ∈ range m, w368966 𝒪 (p l) m k f •
        Y.w178487 (p l) k (p i) = f - ∑ k ∈ range m, w368966 𝒪 (p i) m k f • z⁻¹ ^ (k + 1) := by
      have hf := w354342 m β
      rw [← w388461] at hf
      simp only [v938478.w178487, smul_sub, sum_sub_distrib, smul_ite, smul_zero, p.injective.eq_iff]
      simp only [Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true, ← w080598]
      linear_combination -hf
    have w931373 : w537504 𝒪 (.inr (p i)) (z ^ m * (f - ∑ k ∈ range m, w368966 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)))
        ((∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
          v393700 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) -
          ∑ k ∈ range m, w368966 𝒪 (p i) m k f • PowerSeries.X ^ (m - 1 - k)) := by
      have e : z ^ m * (f - ∑ k ∈ range m, w368966 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)) =
          z ^ m * f - ∑ k ∈ range m, w368966 𝒪 (p i) m k f • z ^ (m - 1 - k) := by
        rw [mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [mul_smul_comm, inv_pow, ← pow_sub₀ _ (𝒪.w405222 _) (by omega : k + 1 ≤ m),
          show m - (k + 1) = m - 1 - k by omega]
      rw [e]
      exact (hS i m β).v121055 (w961129 _ _ _ fun k _ => (w042270.pow _).smul _)
    rw [← hgf] at w931373
    have key := congrArg (PowerSeries.coeff (j + m)) (((w042270.pow m).mul hg).v633342 w931373)
    have w333658 : PowerSeries.coeff (j + m) (∑ k ∈ range m, w368966 𝒪 (p i) m k f •
        (PowerSeries.X : PowerSeries P.L) ^ (m - 1 - k)) = 0 := by
      rw [map_sum]
      exact sum_eq_zero fun k hk => by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, if_neg (by have := mem_range.mp hk; omega), smul_zero]
    rw [PowerSeries.coeff_X_pow_mul, map_sub, w333658, sub_zero, w251240, map_add, PowerSeries.coeff_C] at key
    simp only [map_sum, PowerSeries.coeff_smul, v393700, PowerSeries.coeff_mk, smul_eq_mul] at key
    rw [key]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [if_pos (by omega), show j + m - (m - a) = j + a by omega]

end w387988.w897473
