module
public import P.M01786
public import P.M01095

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {sc : w816080}

theorem w178017.w789799 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, w849085 sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.w223076 sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, w131897 → ZMod (q i)) (w512847 : ∀ i ∈ s, w369767 (Z i)) (V : σ → w131897 → ℤ)
    (hV : ∀ i ∈ s, V (e i) = w136914 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (w681963 : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (w249829 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.w937997 sc a V (w381257 s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w128625 : (0 : ℝ) < N := by linarith
  have w216236 : (0 : ℝ) < G₀ := by linarith
  have w254653 : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, w677583⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [w677583]; positivity
  have w578794 : S ≤ 3 * N * G₀ := by rw [w677583]; nlinarith
  have w109726 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [w677583]; positivity
  have w262360 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, w677583]; nlinarith)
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
  obtain ⟨L, w842274⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← w842274] at w262360 hL
  obtain ⟨w384056, w306446⟩ : ∃ w384056 : ℝ, w384056 = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have w862524 : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul w578794 hL w262360 (by positivity)
  have w380042 : 0 ≤ w384056 := by
    rw [w306446]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 w262360)
    linarith
  have w690640 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have w757326 : w384056 ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left w862524 (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left w690640 (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [w306446]
    linarith
  have w903318 : 2 * S ≤ sc.G := by
    have w911673 : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left w911673 (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have w729139 : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul w690640 hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans w743664
  have hΛ : 8 * S * N ^ 3 * w384056 / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.w659948
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have w368510 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have w335845 : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have w360284 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) w729139 3
    have w581960 : S ≤ sc.G := by linarith
    have w231935 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul w581960 w360284 (by positivity) (by linarith)
    have w619914 : S * N ^ 3 * w384056 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul w231935 w757326 w380042 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * w384056 := mul_nonneg (mul_nonneg hS0 (by positivity)) w380042
    have w376869 : S * N ^ 3 * w384056 * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul w619914 w368510 (by positivity) (by positivity)
    have w534712 : 0 ≤ sc.G ^ 5 := by positivity
    have w008945 := mul_le_mul_of_nonneg_right w335845 w534712
    have e1 : 8 * S * N ^ 3 * w384056 * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * w384056 * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have w694113 : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at w376869
    rw [w694113] at w008945
    linarith
  have w827815 : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← w842274, ← w306446]; exact hΛ
  obtain ⟨w626069, w008207⟩ := w.w250156 s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (w512847 i hi)) (fun i hi => (J i).approx _ (w512847 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ w254653 (by positivity) w677583 w827815
  simp only [one_smul] at w626069 w008207
  rw [← w842274, ← w306446] at w626069
  refine ⟨w.w648343 s _ fun i hi => (J i).mean _ (w512847 i hi),
    w178017.v090508.mono (w := w) w626069 w903318 w757326 (by nlinarith), ?_⟩
  have w599502 := v052466.w600634 (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 (Z i)) →
      dist (w.A.w420401 P ((J i).Y (Z i))) (w.v439092 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (w512847 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at w599502
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have w531659 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w599502 w008207) w531659 ?_
  rintro P _ ⟨hn, hm⟩ E hE w736808
  have w413653 := w684230 hE
  rw [← w.w951617 P sc.n a ha E hE s e he ha0]
  calc dist (w.A.w420401 P (w381257 s fun i => (J i).Y (Z i))) (w381257 s fun i => w.v439092 P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.w420401 P (w381257 s fun i => (J i).Y (Z i))) (w381257 s fun i => w.A.w420401 P ((J i).Y (Z i))) +
          dist (w381257 s fun i => w.A.w420401 P ((J i).Y (Z i)))
            (w381257 s fun i => w.v439092 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.w420401 P ((J i).Y (Z i))) (w.v439092 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (w121177 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨w413653 (e i), ?_⟩
        rw [← hV i hi]
        exact w736808 (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem w178017.w937997.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → ℤ}
    {x : w.A.M.F} (h : w.w937997 sc a V x) (ha : ∀ α, w849085 sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : w328301) :
    w.w937997 sc a (fun α => w205776 g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.w727006 g, ?_⟩, ?_⟩
  · rw [(w099116 g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine v052466.w953472.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE w736808
    have w413653 : ∀ α, w369767 (E α) := w684230 hE
    set E' : σ → w131897 → ZMod ((P : ℕ) ^ sc.n) := fun α => w205776 g⁻¹ (E α) with w656409
    have w745764 : w369767 fun ω α => E' α ω := hE.w205776 g⁻¹
    have w090448 : ∀ α, w205776 g (E' α) = E α := fun α => w063112.w099624 g (E α)
    have w605691 : ∀ α, v780494 (fun ω => E' α ω ≠ w398963 _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ w398963 _ (V α) ω) :=
        (Loc.v908891 ((w413653 α).1.w205776 g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← w428642 g hloc]
      have e1 : w205776 g (fun ω => E' α ω ≠ w398963 _ (V α) ω) = fun ω => w205776 g (E' α) ω ≠ w398963 _ (w205776 g (V α)) ω := rfl
      rw [e1, w090448 α]
      exact w736808 α
    have h1 := hQ E' w745764 w605691
    have hcone : ∀ α, w.v439092 P sc.n (a α) (E α) = g • w.v439092 P sc.n (a α) (E' α) := by
      intro α
      simp only [w178017.v439092]
      split_ifs with h7
      · rw [← (w.core P).w436187 g, (w883580.Cone.w005909 (w.sys P h7) (ha α)).eqv g (E' α) ((w413653 α).w205776 g⁻¹), w090448 α]
      · exact (w834850 g).symm
    have w046396 : (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α)) =
        g • w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E' α) := by
      rw [w093033]; simp only [hcone]
    rw [w484024 P g x, w046396, _root_.dist_smul]
    exact h1

theorem w178017.w937997.v591684 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → w131897 → ℤ} {x x' : w.A.M.F} (h : w.w937997 sc a V x) (h' : w.w937997 sc a V' x')
    (w528567 : ∀ α, v780494 (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (w059889 : ∀ P ∈ sc.ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) ∧
      ∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.w282656
  have he := sc.w126749
  have key : sc.ω.w953472 (1 / 10 + 1 / 10) fun P => dist (w.A.w420401 P x) (w.A.w420401 P x') ≤ 2 * sc.e := by
    refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, w736808⟩ := w059889 P hP
    have h1 := hx E hE fun α => (w736808 α).trans (by linarith)
    have h2 := hx' E hE fun α => (w554496 (E α) (V α) (V' α)).trans (by linarith [w736808 α, w528567 α])
    calc dist (w.A.w420401 P x) (w.A.w420401 P x')
        ≤ dist (w.A.w420401 P x) (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α)) +
            dist (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E α)) (w.A.w420401 P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.w487912; have := sc.w935568; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.w761885 hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := w276883 sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end w883580
