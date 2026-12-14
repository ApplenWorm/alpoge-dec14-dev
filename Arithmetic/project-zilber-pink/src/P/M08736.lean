module
public import P.M77087
public import P.M26039
public import P.M10547
public import P.M52947
public import P.M50779
public import P.M63701
public import P.M40518
public import P.M07097
public import P.M74262
public import P.M39231
public import P.M81303

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w311927
open v746865 w904492

variable {A : v746865} (d : v622112 A) {k : ℕ} (E : v746865.w494126 A k)

theorem w899931 {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem w405602 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) {j : ℕ} (hj : j < 2 * E.w492462)
    (s : Finset Nat.Primes) :
    d.deg (E.w915440 (j + 1)) - d.deg (E.w915440 j) + w322504.w553964 (E.w915440 j) * ht p -
        j * ht p * w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w781849 p (j + 1)) (E.w915440 (j + 1)) -
        2 * w894435 (2 * j + 1) - 3 * w894435 (4 * E.w492462 + 1) ≤
      d.deg ((E.v892529 (v385319 p)).step (E.w492462 - j)) := by
  have hw : ∀ e, A.v968609 (E.w915440 e) := fun e => v746865.w797744 E.tov999155 E.fin e
  have h1 := d.w001528 (ν := v001272.triv A) (w781849 p (j + 1)) (hw (j + 1)) s
    (by simp [v001272.triv])
  have h2 := w668174.w432997 d (v001272.triv A) hc (hw j)
  have h3 := w668174.w565553 d E hc hp hj
  rw [w668174.w079680 E hp j, w668174.w806848 E hp j] at h1
  simp only [v622112.w772610] at h1 h2
  linarith

theorem w139656 {p : ℤ × ℤ} (hp : E.w932892 (v385319 p)) (j : ℕ) :
    w322504.w553964 ((E.v892529 (v385319 p)).step (E.w492462 - j)) = E.w687699 (j + 1) := by
  rw [← w668174.w806848 E hp j]
  have h0 : v385319 p ≠ 0 := hp.1
  have := (E.tov999155.w629235 (j + 1)).w453610 h0
  rw [E.tov999155.w203641 (j + 1) hp, E.tov999155.w541162] at this
  simpa [v746865.w373349, w668174.w110156] using this

theorem w611242 (j : ℕ) : w322504.w553964 (E.w915440 (j + 1)) = w322504.w553964 (E.w915440 j) + E.w687699 (j + 1) := by
  simp [w904492.v999155.w687699]

theorem w598393 (e : ℕ) : e * E.w687699 e - (E.tov999155.w629235 e).v201174 ≤ w322504.w553964 (E.tov999155.w977455 e e) := by
  have hm := (E.tov999155.w629235 e).w934474
  have ht := (E.tov999155.w722305 e).v840176
  have := hm.ge_of_tendsto ht e
  rw [E.tov999155.w541162] at this
  have hb : (E.tov999155.w629235 e).b e = E.tov999155.w977455 e e := rfl
  rw [hb] at this
  linarith

theorem w343081 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) :
    d.D (E.v892529 (v385319 p)) = ∑ j ∈ Finset.range (2 * E.w492462), -d.deg ((E.v892529 (v385319 p)).step (E.w492462 - j)) := by
  have := w272062.w975951 d E hc
  rwa [E.tov999155.w775319 hp] at this

theorem w013512 {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.v565840.v201174 ≤ ∑ v, w530770 (E.z v) (E.v565840.v892529 (-(E.g v 0 1), E.g v 0 0)) - w225675 (E.v565840.v892529 p) ^ 2 := by
  have h1 := E.tov999155.w264937
  have h2 := E.v565840.w439138 hp
  have h3 : ∀ v, E.v565840.w625229 (E.g v) (E.z v) (E.R v) ≤ w530770 (E.z v) (E.v565840.v892529 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (w904492.w072233 (E.det v) E.v565840 (E.z v) (E.R v) (E.int v)).2
  simp only [w904492.v999155.w943908] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem w367223 (hR : 1 ≤ E.w492462) :
    ∑ v, -d.D (E.z v) - 90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ d.deg (E.w915440 (2 * E.w492462)) := by
  have := w982506.w375583 E d hR (e := 2 * E.w492462) (by omega) ∅
  simpa using this

theorem w966712 : d.deg (E.w915440 0) = 0 := by
  have : E.w915440 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← v622112.w772610 d, v622112.w000748]

theorem w980374 (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [v746865.w494126.u, hg v]

theorem w287440 (d : v622112 A) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.w492462) :
    ∃ s : Finset Nat.Primes, Real.log Q * (w322504.w553964 (E.w977455 e e) - w322504.w553964 (E.w915440 e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w781849 ((Q : ℤ), (1 : ℤ)) e) (E.w915440 e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.w932892 (v385319 ((Q : ℤ), (1 : ℤ))) := v645675.w892685 E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := w467632 E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (w668174.w938316 (w668174.w746958 E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.v968609 (E.w915440 e) := v746865.w797744 E.tov999155 E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.w546686 ℓ (w781849 ((Q : ℤ), (1 : ℤ)) e) (E.w915440 e) ≠ ⊤ :=
    fun ℓ => v746865.w892656 ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.w884184 ℓ (w781849 ((Q : ℤ), (1 : ℤ)) e) (E.w915440 e) := fun ℓ => by
    rw [v746865.w868590]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [w668174.w534353 (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [w980374 E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (w322504.w553964 (E.w977455 e e) - w322504.w553964 (E.w915440 e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w781849 ((Q : ℤ), (1 : ℤ)) e) (E.w915440 e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (w463900 ℓ)

theorem w818903 {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : w894435 m ≤ w894435 m' := by
  unfold w894435
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have w308160 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl w308160 (by linarith)

theorem w731693 (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.w492462) :
    d.deg (E.w915440 (j + 1)) - d.deg (E.w915440 j) - Real.log Q * (E.tov999155.w629235 (j + 1)).v201174 -
        5 * w894435 (4 * E.w492462 + 1) ≤ d.deg ((E.v892529 (v385319 ((Q : ℤ), (1 : ℤ)))).step (E.w492462 - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.w932892 (v385319 ((Q : ℤ), (1 : ℤ))) := v645675.w892685 E hg hQ
  obtain ⟨s, hs⟩ := w287440 E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := w405602 d E hc hp hj s
  rw [w139656 E hp j, w899931 hQ] at h
  have h3 := w598393 E (j + 1)
  have h4 := w611242 E j
  have hm : w894435 (2 * j + 1) ≤ w894435 (4 * E.w492462 + 1) := w818903 (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem w848673 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.w492462 : ℝ) - j - 1) (E.w492462 - j)) :
    E.tov999155.v498322 a = j + 1 := by
  have hc : ⌈a⌉ = (E.w492462 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [w904492.v999155.v498322, hc]
  omega

theorem w383669 : ∑ j ∈ Finset.range (2 * E.w492462), (E.tov999155.w629235 (j + 1)).v201174 ≤ E.v565840.v201174 := by
  set f : ℝ → ℝ := fun a => (E.v565840.step a).v201174 with hf
  have w029106 : ∀ a, 0 ≤ f a := fun a => w904492.w657597.w609642 _
  have hint : Integrable f := w904492.w912438.w089183 E.v565840
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.w492462 : ℝ) - j - 1) (E.w492462 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.w492462)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have w107972 : ∀ j, ∫ a in s j, f a = (E.tov999155.w629235 (j + 1)).v201174 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.tov999155.w629235 (j + 1)).v201174)
      (fun a ha => by simp only [hf]; rw [show E.v565840.step a = E.tov999155.w629235 (E.tov999155.v498322 a) from rfl,
        w848673 E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.w492462), (E.tov999155.w629235 (j + 1)).v201174
      = ∑ j ∈ Finset.range (2 * E.w492462), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (w107972 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.w492462), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall w029106)
    _ = E.v565840.v201174 := rfl

end w311927

theorem w403707 {A : v746865} {d : v622112 A} (hA : d.w339979 2000) {k : ℕ} (E : v746865.w494126 A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.v892529 (v385319 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, w530770 (E.z v) (E.v565840.v892529 (v385319 (-((v : ℕ) : ℤ), 1))) -
        w225675 (E.v892529 (v385319 (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with w218842
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.w932892 (v385319 p) := v645675.w892685 E hg hQ
  have w181890 : E.w492462 = k * R := by
    simp [w904492.v999155.w492462, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have w221479 : 1 ≤ E.w492462 := by rw [w181890]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := w311927.w343081 d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.w492462), -d.deg ((E.v892529 (v385319 p)).step (E.w492462 - j)) ≤
      ∑ j ∈ Finset.range (2 * E.w492462), (-(d.deg (E.w915440 (j + 1)) - d.deg (E.w915440 j)) +
        Real.log Q * (E.tov999155.w629235 (j + 1)).v201174 + 5 * w894435 (4 * E.w492462 + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := w311927.w731693 d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have w427663 : ∑ j ∈ Finset.range (2 * E.w492462), (d.deg (E.w915440 (j + 1)) - d.deg (E.w915440 j)) =
      d.deg (E.w915440 (2 * E.w492462)) - d.deg (E.w915440 0) := Finset.sum_range_sub (fun j => d.deg (E.w915440 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.w492462), (-(d.deg (E.w915440 (j + 1)) - d.deg (E.w915440 j)) +
        Real.log Q * (E.tov999155.w629235 (j + 1)).v201174 + 5 * w894435 (4 * E.w492462 + 1)) =
      -(d.deg (E.w915440 (2 * E.w492462)) - d.deg (E.w915440 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.w492462), (E.tov999155.w629235 (j + 1)).v201174 +
        ((2 * E.w492462 : ℕ) : ℝ) * (5 * w894435 (4 * E.w492462 + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, w427663, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := w311927.w367223 d E w221479
  rw [Finset.sum_neg_distrib] at hΓ
  have w782111 := w311927.w966712 d E
  have w375690 := w311927.w383669 E
  have w427098 := w311927.w013512 E (p := v385319 p) hp.1
  rw [E.tov999155.w775319 hp] at w427098
  have w925635 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = v385319 (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, w837720, v385319]
  simp only [w925635] at w427098
  have w592248 := w668174.w716618 E.w492462
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w820559 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have w406342 : (E.w492462 : ℝ) = k * R := by exact_mod_cast w181890
  have w091241 : (E.H : ℝ) = k := by exact_mod_cast hH
  have w455866 : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have w826553 : Real.log (2 * E.H * E.w492462) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [w091241, w406342]; exact Real.log_le_log (by positivity) (by nlinarith)
  have w837082 : Real.log (2 * E.w492462) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [w406342]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.w492462 : ℕ) : ℝ) = 2 * (E.w492462 : ℝ) := by push_cast; ring
  rw [hcast] at w592248 hsum
  have w809222 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.w492462 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [w406342]; ring
  have hA : 90 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left w826553 (by positivity)
  have hB : 200 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.w492462) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left w837082 (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have w043364 : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this w455866
  have w670647 := mul_le_mul_of_nonneg_left (w375690.trans w427098) hL
  rw [w782111] at hsum
  linarith

end w883580
