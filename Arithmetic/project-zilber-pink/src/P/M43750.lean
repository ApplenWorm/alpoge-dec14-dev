module
public import P.M42796
public import P.M30483
public import P.M05796
public import P.M12591
public import P.M98436
public import P.M19182

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080}

private theorem w225491 {β γ : Type} (E : w131897 → β) (f : γ → β) (V V' : w131897 → γ) :
    v780494 (fun o => E o ≠ f (V' o)) ≤ v780494 (fun o => E o ≠ f (V o)) + v780494 (fun o => V o ≠ V' o) := by
  unfold v780494
  calc w682678.real {o | E o ≠ f (V' o)} ≤ w682678.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ w682678.real {o | E o ≠ f (V o)} + w682678.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem w178017.w407568 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V : ν → w131897 → 𝓞 L} (h : w.w356504 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : w369767 (E i) :=
  w883580.w684230 h.1 i

open Classical in
private theorem w178017.w223458 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V : ν → w131897 → 𝓞 L} (h : w.w356504 P n ε E V) (g : w328301) :
    w369767 fun o i => w205776 g⁻¹ (E i) o :=
  h.1.w205776 g⁻¹

theorem w178017.w789799 {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, w849085 sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.w223076 sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.w231743 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, w131897 → w778835 w.D (q i)) (w512847 : ∀ i ∈ s, w369767 (Z i)) (V : ν → w131897 → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.w623945 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (w681963 : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (w249829 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.w809109 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.w937997 sc a V (w381257 s fun i => (J i).Y (Z i)) := by
  rename_i w554030 _
  clear w554030
  classical
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w128625 : (0 : ℝ) < N := by linarith
  have w216236 : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have w402971 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le w271105
  have w254653 : e₀ ≤ 1 := by linarith
  obtain ⟨S, w677583⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [w677583]; positivity
  have w578794 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [w677583]
    linarith
  have w109726 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [w677583]; positivity
  have w262360 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, w677583]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have w160814 : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log w128625 hN'
        _ = sc.T := Real.log_exp _
    have w911673 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos w109726
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) w128625).ne' (div_pos w216236 he₀).ne',
            Real.log_mul (by norm_num) w128625.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨w435135, w842274⟩ : ∃ w435135 : ℝ, w435135 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← w842274] at w262360 hL
  obtain ⟨w384056, w306446⟩ : ∃ w384056 : ℝ, w384056 = N * G₀ + w.w809109 * N * S * w435135 := ⟨_, rfl⟩
  have w862524 : S * w435135 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul w578794 hL w262360 (by positivity)
  have hc0 : 0 ≤ w.w809109 := by linarith
  have w380042 : 0 ≤ w384056 := by
    rw [w306446]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.w809109 * (N : ℝ) * (S * w435135) := mul_nonneg (by positivity) (mul_nonneg hS0 w262360)
    nlinarith
  have w690640 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le w271105 (by linarith)
  have w966046 : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left w690640 (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le w271105 hG₀) hA
  have w562137 : N ^ 2 * sc.T * G₀ ≤ w.w809109 * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left w966046 hc1
  have w568790 : 50 * (w.w809109 * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.w809109 * (N ^ 2 * sc.T * G₀)) = 50 * w.w809109 * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have w757326 : w384056 ≤ sc.G := by
    have h1 : w.w809109 * (N : ℝ) * (S * w435135) ≤ w.w809109 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left w862524 (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.w809109 * (N ^ 2 * sc.T * G₀) := hA.trans w562137
    have h5 : w.w809109 * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.w809109 * (N ^ 2 * sc.T * G₀)) := by ring
    have w911673 : w.w809109 * N * S * w435135 = w.w809109 * N * (S * w435135) := by ring
    rw [w306446, w911673]
    linarith
  have w903318 : 2 * S ≤ sc.G := by linarith
  have w089876 : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le w690640 hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left w089876 (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have w729139 : (N : ℝ) ≤ sc.G := by linarith
  have w344235 : w.w809109 ≤ w.w809109 * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have w382075 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans w743664
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * w384056) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.w659948
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have w368510 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have w560478 : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have w360284 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) w729139 3
    have w581960 : S ≤ sc.G := by linarith
    have w231935 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul w581960 w360284 (by positivity) (by linarith)
    have w619914 : S * N ^ 3 * w384056 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul w231935 w757326 w380042 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * w384056 := mul_nonneg (mul_nonneg hS0 (by positivity)) w380042
    have w405891 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * w384056) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul w382075 w619914 hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * w384056) := mul_nonneg (by positivity) hX
    have w376869 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * w384056) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul w405891 w368510 (by positivity) (by positivity)
    have w816346 : 0 ≤ sc.G ^ 6 := by positivity
    have w008945 := mul_le_mul_of_nonneg_right w560478 w816346
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * w384056) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * w384056) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have w694113 : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at w376869
    rw [w694113] at w008945
    linarith
  have w827815 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.w809109 * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← w842274, ← w306446]; exact hΛ
  obtain ⟨w626069, w008207⟩ := w.w250156 s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).w252960 _ (w512847 i hi)).v463997) (fun i hi => (J i).approx _ (w512847 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ w254653 (by positivity) w677583 w827815
  simp only [one_smul] at w626069 w008207
  rw [← w842274, ← w306446] at w626069
  refine ⟨w.w648343 s _ fun i hi => ((J i).w252960 _ (w512847 i hi)).v463997,
    w178017.v090508.mono w w626069 w903318 w757326 (by linarith), ?_⟩
  have w599502 := v052466.w600634 (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 (e i).2) (Z i o)) →
      dist (w.v040221 P ((J i).Y (Z i))) (w.v886128.v439092 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (w512847 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at w599502
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have w211589 : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have w531659 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w599502 w008207) w531659 ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have w413653 := w.w407568 hE
  have hci := w.w951617 P sc.n a ha E hE.1 s e he ha0
  have w441161 : ∀ i ∈ s, v780494 (fun o => E (e i) o ≠ w.w293067 P sc.n (w136914 (w.v072991 (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.w293067 P sc.n) (w.w453859 (e i).2 (Z i) o)
  calc dist (w.v040221 P (w381257 s fun i => (J i).Y (Z i))) (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i))
      = dist (w.v040221 P (w381257 s fun i => (J i).Y (Z i)))
          (w381257 s fun i => w.v886128.v439092 P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.v040221 P (w381257 s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.v040221 P (w381257 s fun i => (J i).Y (Z i))) (w381257 s fun i => w.v040221 P ((J i).Y (Z i))) +
          dist (w381257 s fun i => w.v040221 P ((J i).Y (Z i)))
            (w381257 s fun i => w.v886128.v439092 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.v040221 P ((J i).Y (Z i))) (w.v886128.v439092 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (w121177 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨w413653 (e i), w441161 i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have w671154 : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem w178017.w937997.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → w131897 → 𝓞 L} {x : w.W.M.F} (h : w.w937997 sc a V x) (hω : w.w231743 sc.ω)
    (ha : ∀ i, w849085 sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : w328301) :
    w.w937997 sc a (fun α => w205776 g (V α)) (g • x) := by
  rename_i w554030
  clear w554030
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, w178017.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(w099116 g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine v052466.w953472.mono (ω := sc.ω) hM le_rfl ?_
    intro P w572634 hQ E hE
    have hP : P ∈ w.w467740 := hω w572634
    have w413653 : ∀ i, w369767 (E i) := w.w407568 hE
    set E' : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n) := fun i => w205776 g⁻¹ (E i) with w656409
    have w090448 : ∀ i, w205776 g (E' i) = E i := fun i => w063112.w099624 g (E i)
    have w605691 : w.w356504 P sc.n sc.τ E' V := by
      refine ⟨w.w223458 hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.w293067 P sc.n (τ' • V α o)) :=
        (Loc.v908891 ((w413653 (α, τ')).1.w205776 g⁻¹) ((hV α).comp fun v : 𝓞 L => w.w293067 P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← w428642 g hloc]
      have e1 : w205776 g (fun o => E' (α, τ') o ≠ w.w293067 P sc.n (τ' • V α o)) =
          fun o => w205776 g (E' (α, τ')) o ≠ w.w293067 P sc.n (τ' • w205776 g (V α) o) := rfl
      rw [e1, w090448 (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' w605691
    have hcone : ∀ i, w.v886128.v439092 P sc.n (a i) (E i) = g • w.v886128.v439092 P sc.n (a i) (E' i) := by
      intro i
      simp only [w883580.w178017.v439092]
      split_ifs with h7
      · rw [← (w.v886128.core P).w436187 g,
          (w883580.Cone.w005909 (w.v886128.sys P h7) (ha i)).eqv g (E' i) ((w413653 i).w205776 g⁻¹), w090448 i]
      · exact (w834850 g).symm
    have w046396 : (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) =
        g • w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E' i) := by
      rw [w093033]; simp only [hcone]
    rw [w.w437036 hP g x]
    calc dist (g • w.v040221 P x) (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i))
        = dist (g • w.v040221 P x) (g • w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.v040221 P x) z) w046396
      _ = dist (w.v040221 P x) (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem w178017.w937997.v591684 {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → w131897 → 𝓞 L} {x x' : w.W.M.F}
    (h : w.w937997 sc a V x) (h' : w.w937997 sc a V' x') (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ sc.T)
    (w528567 : ∀ α, v780494 (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (w059889 : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n), w.w356504 P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i w554030
  clear w554030
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.w282656
  have he := sc.w126749
  have key : sc.ω.w953472 (1 / 10 + 1 / 10) fun P => dist (w.v040221 P x) (w.v040221 P x') ≤ 2 * sc.e := by
    refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, w904687, w736808⟩ := w059889 P hP
    have h1 := hx E ⟨w904687, fun α τ' => (w736808 α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨w904687, fun α τ' =>
      (w225491 (E (α, τ')) (fun v => w.w293067 P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [w736808 α τ', w528567 α])⟩
    calc dist (w.v040221 P x) (w.v040221 P x')
        ≤ dist (w.v040221 P x) (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) +
            dist (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) (w.v040221 P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.w487912; have := sc.w935568; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.w761885 hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := w276883 w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end w883580.Field.v690086
