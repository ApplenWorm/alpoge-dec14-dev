module
public import P.M49581
public import P.M74262
import P.M76341
import P.M88110
import P.M64247
import P.M77897

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem w979658 {N : w322504.{0} K} (d : w322504.w976979 M N) (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.w392085 (D.z v)) (e : ℕ) : d.w779923 _ (D.w915440 e) ≤ D'.w915440 e := by
  classical
  unfold v999155.w915440
  refine le_iInf fun v => ((d.w779923 _).mono (iInf_le _ v)).trans ?_
  have hu := (w879700 (D.det v) e).isUnit
  rw [d.w533253 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine v747052.Sub.v146988 _ ?_
  unfold w264436
  exact le_iInf fun j => ((d.w779923 _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace v999155
variable (D : v999155 M k)
theorem w567093 (p : K × K) (a : ℝ) : (D.v565840.v892529 p).step a = (D.w629235 (D.v498322 a)).v892529 p :=
  (D.v565840.w663251 p).w120855 a
theorem w775319 {p : K × K} (hp : D.w932892 p) : D.v565840.v892529 p = D.v892529 p :=
  w560912.ext (funext fun a => by rw [w567093, D.w542641 hp, D.w203641 _ hp])
set_option linter.unusedVariables false in
theorem w093978 {p : K × K} (hp : p ≠ 0) : w327685 (D.v565840.v892529 p) D.w492462 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [w567093, w567093, v498322, v498322, Int.ceil_intCast]
  · rw [w567093, w043232.w759288 D (by simp [v498322, Int.ceil_neg]; omega),
      w657597.w166962]
  · rw [w567093, show D.v498322 (D.w492462 + 1) = 0 by simp [v498322], w043232.w155779,
      w657597.w166962]
private theorem w647229 (p : K × K) (j : ℕ) :
    (D.v565840.v892529 p).step (D.w492462 - j) = (D.w629235 (j + 1)).v892529 p := by
  rw [w567093, w043232.w533011]
theorem w933723 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (D.w915440 e) = ∑ j ∈ Finset.range e, w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) := by
  simp only [w647229, w657597.w453610 _ hp, w541162, w687699, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => w322504.w553964 (D.w915440 j)), w151658.w207618, sub_zero]
theorem w818702 {p : K × K} (hp : p ≠ 0) : (D.v565840.v892529 p).v463997 = ∑ v, (D.z v).v463997 := by
  have h := (D.w093978 hp).w499633
  have h' := D.w872725 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.w933723 hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [w492462, Nat.cast_sum] at h
  linarith
theorem w584842 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.w492462), w322504.w553964 (D.w915440 (e + 1)) =
    (w225675 (D.v565840.v892529 p) ^ 2 + (2 * D.w492462 + 1) * ∑ v, (D.z v).v463997 + D.w492462 * (D.w492462 + 1) * M.v296260) / 2 := by
  have hI := D.w093978 hp
  have h1 :=
    w043232.w184628 (fun j => w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j))) (2 * D.w492462)
  simp only [← D.w933723 hp] at h1
  rw [h1, hI.w803044, ← D.w818702 hp]
  have h2 := hI.w499633
  have h3 : ∑ j ∈ Finset.range (2 * D.w492462),
        ((2 * D.w492462 : ℕ) - j : ℝ) * w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) =
      (∑ j ∈ Finset.range (2 * D.w492462),
          (2 * ((D.w492462 : ℝ) - j) - 1) * w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) +
        (2 * D.w492462 + 1) *
          ∑ j ∈ Finset.range (2 * D.w492462), w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem w399266 {𝔟 : w657597 M} (h : 𝔟.w015542) : Tendsto
    (fun e : ℕ => w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) - (e - D.w492462) * 𝔟.v857391) atTop (𝓝 (D.w850399 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.w492462 := by rw [w492462, Finset.mul_sum]
  have hj := 𝔟.w363276 D.g D.det D.w560302 (fun v => 2 * D.R v) fun v => w022620 (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← w086221] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.w492462)]
  convert (hj.sub h.v840176).sub_const (D.w492462 * 𝔟.v857391) using 1
  · funext e
    push_cast
    ring
  · simp only [w850399, w657597.w625229, Finset.sum_sub_distrib, ← Finset.sum_mul, w492462, Nat.cast_sum]
    ring_nf
theorem w597048 {𝔟 : w657597 M} (h : 𝔟.w015542) {p : K × K} (hp : p ≠ 0) :
    D.w850399 𝔟 ≤ w530770 (w560912.v777704 (𝔟.v892529 p)) (D.v565840.v892529 p) := by
  refine le_of_tendsto (D.w399266 h) (eventually_atTop.2 ⟨2 * D.w492462, fun e he => ?_⟩)
  have h1 := w043232.w895724 (D.w093978 hp) (𝔟.v892529 p) he
  have h2 := w043232.w552310 D 𝔟 hp e
  simp only [w647229, w657597.w453610 _ hp] at h1
  linarith
private theorem w429924 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    w530770 (w560912.v777704 ((D.w629235 e).v892529 p)) (D.v565840.v892529 p) = w322504.w553964 (D.w915440 e) - (e - D.w492462) * D.w687699 e := by
  have h1 :=
    w043232.w895724 (D.w093978 hp) ((D.w629235 e).v892529 p) (n := e + 2 * D.w492462) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      w322504.w553964 (M := M) ((D.w629235 e).v892529 p ⊓ (D.v565840.v892529 p).step (D.w492462 - i)) =
        w322504.w553964 (M := M) ((D.v565840.v892529 p).step (D.w492462 - i)) := fun i hi => by
    rw [w647229,
      inf_eq_right.2 (w657597.v422210 (w043232.w229854 D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.w492462),
      w322504.w553964 (M := M) ((D.w629235 e).v892529 p ⊓ (D.v565840.v892529 p).step (D.w492462 - (e + i : ℕ))) =
        D.w687699 e := fun i _ => by
    rw [w647229, inf_eq_left.2 (w657597.v422210 (w043232.w229854 D (by omega)) p),
      w657597.w453610 _ hp, w541162]
  rw [Finset.sum_congr rfl h2, ← D.w933723 hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, w657597.w453610 _ hp, w541162] at h1
  push_cast at h1
  linarith
theorem w685508 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.w850399 (D.w629235 e) = w530770 (w560912.v777704 ((D.w629235 e).v892529 p)) (D.v565840.v892529 p) := by
  refine le_antisymm (D.w597048 (D.w722305 e) hp) ?_
  rw [D.w429924 e hp]
  refine ge_of_tendsto (D.w399266 (D.w722305 e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.w643321 e (e + j) ≤ (D.w629235 e).b (e + j) ⊓ D.w915440 (e + j) :=
    le_inf (D.w718667 (by omega)) (D.w600021 (by omega))
  have h2 := w322504.w168669 h1
  rw [D.w519317] at h2
  rw [w541162]
  push_cast
  linarith
theorem w747571 {𝔟 w359321 : w657597 M} (h : 𝔟.w015542) (h' : w359321.w015542) :
    D.w850399 𝔟 + D.w850399 w359321 ≤ D.w850399 (𝔟.v769418 w359321) + D.w850399 (𝔟.v467638 w359321) := by
  refine le_of_tendsto_of_tendsto' ((D.w399266 h).add (D.w399266 h'))
    ((D.w399266 (h.v769418 h')).add (D.w399266 (h.v467638 h'))) fun e => ?_
  have hm := w322504.w863387 (𝔟.b e ⊓ D.w915440 e) (w359321.b e ⊓ D.w915440 e)
  have h1 : 𝔟.b e ⊓ D.w915440 e ⊔ w359321.b e ⊓ D.w915440 e ≤ (𝔟.v769418 w359321).b e ⊓ D.w915440 e :=
    sup_le (inf_le_inf_right _ (w657597.v186788.1 w657597.w250546 e))
      (inf_le_inf_right _ (w657597.v186788.1 w657597.w850906 e))
  have h2 : 𝔟.b e ⊓ D.w915440 e ⊓ (w359321.b e ⊓ D.w915440 e) = (𝔟.v467638 w359321).b e ⊓ D.w915440 e := by
    show _ = 𝔟.b e ⊓ w359321.b e ⊓ D.w915440 e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.w492462) * (𝔟.v769418 w359321).v857391 + ((e : ℝ) - D.w492462) * (𝔟.v467638 w359321).v857391 =
      ((e : ℝ) - D.w492462) * 𝔟.v857391 + ((e : ℝ) - D.w492462) * w359321.v857391 := by
    rw [← mul_add, ← mul_add, w657597.w302757 h h']
  rw [h2] at hm
  linarith [w322504.w168669 h1]
theorem w222906 {N : w322504.{0} K} (d : w322504.w976979 M N) (D' : v999155 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.w392085 (D.z v)) {𝔟 : w657597 M} (h : 𝔟.w015542) : D.w850399 𝔟 ≤ D'.w850399 (𝔟.w954380 d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.w829260 d h
  have w181890 : D'.w492462 = D.w492462 := by simp [w492462, hR]
  refine le_of_tendsto_of_tendsto' (D.w399266 h) (D'.w399266 hf) fun e => ?_
  rw [hrk, w181890]
  have hs : d.w779923 (Fin e) (𝔟.b e) ≤ (𝔟.w954380 d).b e :=
    w151658.w999519 (fun e => d.w779923 (Fin e) (𝔟.b e)) e
  have h1 : d.w779923 _ (𝔟.b e ⊓ D.w915440 e) ≤ (𝔟.w954380 d).b e ⊓ D'.w915440 e :=
    ((d.w779923 _).mono.map_inf_le _ _).trans (inf_le_inf hs (w979658 d D D' hg hR hz e))
  linarith [w322504.w168669 h1, d.w554937 _ (𝔟.b e ⊓ D.w915440 e)]
omit [Infinite K] in
private theorem w468790 (c : w569116 M) :
    Integrable (fun a => D.w850399 (c.step a) - if a < 0 then ∑ v, (D.z v).v463997 else 0) ∧
      D.w943908 c = ∫ a, (D.w850399 (c.step a) - if a < 0 then ∑ v, (D.z v).v463997 else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).w625229 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).v463997 else 0 := fun v =>
    w043232.w855786 c (fun 𝔟 : w657597 M => 𝔟.w625229 (D.g v) (D.z v) (D.R v))
      ((w043232.w968896 (D.det v) (D.int v) ⊥).trans
        (by rw [w560912.w390320, w468558]))
      ((w043232.w968896 (D.det v) (D.int v) ⊤).trans (w560912.w259590 _))
  have hd : Integrable fun a => (c.step a).v201174 := by
    simpa using
      w043232.w855786 c w657597.v201174 (w657597.w079396 ⊥).2 (w657597.w079396 ⊤).2
  have he : ∀ a, D.w850399 (c.step a) - (if a < 0 then ∑ v, (D.z v).v463997 else 0) =
      ∑ v, ((c.step a).w625229 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).v463997 else 0) -
        (c.step a).v201174 := by
    intro a
    split_ifs <;> simp [w850399, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem w973928 (c : w569116 M) {p : K × K} (hp : p ≠ 0) :
    D.w943908 c ≤ w530770 (c.v892529 p) (D.v565840.v892529 p) := by
  obtain ⟨hi, he⟩ := D.w468790 c
  obtain ⟨hi', w681963⟩ := w043232.w447700 (c.v892529 p) (D.v565840.v892529 p)
  rw [D.w818702 hp] at hi' w681963
  rw [he, w681963]
  refine integral_mono hi hi' fun a => ?_
  simp only [w569116.v892529, w023178.w120855]
  exact sub_le_sub_right (D.w597048 (c.deg a) hp) _
theorem w242273 (c : w569116 M) : D.w943908 c ≤ c.w545985 D.v565840 :=
  ge_of_tendsto' (w569116.w915945 c D.v565840) fun s => D.w973928 c (w420380 s)
theorem w264937 : D.w943908 D.v565840 = D.v565840.w545985 D.v565840 := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.w242273 _) (le_of_eq ?_)
  rw [w569116.w439138 _ hp, ← w206583, (D.w468790 _).2,
    (w043232.w447700 _ _).2, D.w818702 hp]
  congr 1
  funext a
  rw [w567093, ← D.w685508 _ hp]
  rfl
end v999155
theorem w223431 (D D' : v999155 M k) (hg : D.g = D'.g) : D.v565840.w619297 D'.v565840 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : w569116 M, D.w943908 c = ∑ v, c.v748064 (D.g v) (D.z v) - c.v201174 := fun c => by
    rw [v999155.w943908, Finset.sum_congr rfl fun v _ => (w569116.w588048 (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : w569116 M, D'.w943908 c = ∑ v, c.v748064 (D.g v) (D'.z v) - c.v201174 := fun c => by
    rw [v999155.w943908,
      Finset.sum_congr rfl fun v _ => (w569116.w588048 (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    w569116.w169465 (D.det v) D.v565840 D'.v565840 (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.v565840 ▸ D.w242273 D'.v565840
  have a2 := hD' D.v565840 ▸ D'.w242273 D.v565840
  have a3 := hD D.v565840 ▸ D.w264937
  have w560602 := hD' D'.v565840 ▸ D'.w264937
  have hc := w043232.w357090 D.v565840 D'.v565840
  unfold w569116.w619297 at hs ⊢
  exact w043232.w029662 (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem w477901 (D D' : v999155 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.v565840.v892529 p) (D'.v565840.v892529 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (w223431 D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [v758105, ← w569116.w439138 _ hp, ← w569116.w439138 _ hp]
  linarith [w569116.w467396 D.v565840 D'.v565840 hp]
theorem v585129 (D : v999155 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, w530770 (D.z v) y ≤ w530770 (D.v565840.v892529 p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, w530770 (w560912.v777704 S) (D.z v) ≤ w530770 (w560912.v777704 S) (D.v565840.v892529 p) := fun S => by
    have := D.w597048 (w657597.w079396 S).1 hp
    rwa [v999155.w850399, (w657597.w079396 S).2, sub_zero, w657597.w166962,
      Finset.sum_congr rfl fun v _ => w043232.w968896 (D.det v) (D.int v) S] at this
  have w573381 := fun v => w043232.w447700 y (D.z v)
  obtain ⟨hi, he⟩ := w043232.w447700 y (D.v565840.v892529 p)
  rw [w044525, he, Finset.sum_congr rfl fun v _ => (w044525 _ _).trans (w573381 v).2,
    ← integral_finsetSum _ fun v _ => (w573381 v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (w573381 v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.w818702 hp]
  split_ifs <;> simp <;> linarith
theorem w304244 (D : v999155 M 2) (p : K × K) (hp : p ≠ 0) : D.v565840.v892529 p = D.z 0 ⊞₂ D.z 1 := by
  refine (w560912.w044329 (fun a b => ?_) ?_).symm
  · have h := w043232.w811483 D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.w818702 hp, Fin.sum_univ_two]
theorem w781495 (D : v999155 M 1) (p : K × K) (hp : p ≠ 0) : D.v565840.v892529 p = D.z 0 := by
  refine (w560912.w112386 (fun a => ?_) ?_).symm
  · simpa using w043232.w811483 D (fun _ => a) p
  · rw [D.w818702 hp, Fin.sum_univ_one]
theorem w867930 (D : v999155 M 0) (p : K × K) (hp : p ≠ 0) : D.v565840.v892529 p = 0 := by
  have hI := D.w093978 hp
  rw [show D.w492462 = 0 by simp [v999155.w492462]] at hI
  refine (w560912.w112386 (fun a => ?_) ?_).symm
  · rw [w560912.w767154]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.v565840.v892529 p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.w818702 hp, w560912.w745794]
    simp
end w904492
end w357961
